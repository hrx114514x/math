import Suite.FKSSamplingPlaneExecutableRestore
import Suite.FKSSamplingPlaneContractLift
import Suite.FKSSamplingExecutableGainPick

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option maxHeartbeats 2650000
set_option linter.unusedSectionVars false
section
variable {E X : Type} [DecidableEq E] [DecidableEq X]

def samplingLiftList (f : X ↪ E) (L : List (SamplingAtom X)) : List (SamplingAtom E) :=
  L.map (fun a=>(a.1,a.2.map f))

theorem sampling_lift_list_total (f : X↪E) (L : List (SamplingAtom X)) :
    total (samplingLiftList f L)=total L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [samplingLiftList,total,← ih]

theorem sampling_lift_list_marginal (f : X↪E) (L : List (SamplingAtom X)) (e : X) :
    listSampleMarginal (f e) (samplingLiftList f L)=listSampleMarginal e L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change (if f e∈a.2.map f then a.1 else 0)+listSampleMarginal (f e) (samplingLiftList f L)=
      (if e∈a.2 then a.1 else 0)+listSampleMarginal e L
    rw [ih]
    simp

theorem sampling_lift_list_grid (f : X↪E) (L : List (SamplingAtom X)) (D : ℕ)
    (hL : ∀ a∈L,denominatorGrid D a.1) :
    ∀ a∈samplingLiftList f L,denominatorGrid D a.1 := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact hL b hb
end

section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- At a contraction's return, first explicitly thin the contracted
rational law to the old ranks, then lift actual labels and restore
with the no-extra-grid executable plane procedure. -/
def samplingRestoreContractedList (ed : E→Finset V) (S : Finset E) (y : E→ℚ)
    (L : List (SamplingAtom {e : E // e∉S})) : List (SamplingAtom E) :=
  let f : {e : E // e∉S} ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let T := samplingSortedClip (fun e=>y e.val) L
  samplingPlaneRationalRestore ed S (samplingLiftList f T) y

theorem sampling_restore_contracted_list_correct (ed : E→Finset V) (x : E→ℝ)
    (S : Finset E) (k : ℕ) (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty) (hS : S.Nonempty)
    (P : SupportedPlane (fun e : ↥S=>ed e.val) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (L : List (SamplingAtom {e : E // e∉S})) (y : E→ℚ)
    (hp : SamplingListProbability (fun e : {e : E // e∉S}=>contractPlaneEdge ed S e.val) L)
    (hMass : ∀ e : {e : E // e∉S},(listSampleMarginal e L:ℝ)=
      discount (contractPlaneEdge ed S e.val).card*x e.val)
    (hy : ∀ e,(y e:ℝ)=edgeMass ed x e)
    (hLine : ∀ e∈S,(k:ℝ)*(rankFactor k-∑ j∈S,x j)≤edgeMass ed x e) :
    let M := samplingRestoreContractedList ed S y L
    SamplingListProbability ed M ∧ M.length≤L.length+Fintype.card E ∧
      (∀ e,listSampleMarginal e M=y e) ∧
      ∀ D, (∀ e,denominatorGrid D (y e))→(∀ a∈L,denominatorGrid D a.1) →
        ∀ a∈M,denominatorGrid D a.1 := by
  classical
  intro M
  let X := {e : E // e∉S}
  let f : X↪E := ⟨Subtype.val,Subtype.val_injective⟩
  let E' (e : X) := contractPlaneEdge ed S e.val
  let T := samplingSortedClip (fun e : X=>y e.val) L
  let R := samplingLiftList f T
  have hy0 (e : E) : 0≤y e := by
    have H : 0≤edgeMass ed x e := mul_nonneg (sampling_discount_nonneg (hne e).card_pos) (hx.1 e)
    rw [← hy] at H
    exact_mod_cast H
  obtain ⟨hV,hT,hMarg,hLen⟩ :=
    sampling_sorted_clip_properties E' L (fun e=>y e.val) hp.1 hp.2 (fun e=>hy0 e.val)
  have hY (e : X) : y e.val≤listSampleMarginal e L := by
    have H := mul_le_mul_of_nonneg_right
      (sampling_discount_le (contractPlaneEdge_nonempty ed S e.val (hne e.val)).card_pos
        (contractPlaneEdge_card_le ed S e.val)) (hx.1 e.val)
    have H' : (y e.val:ℝ)≤(listSampleMarginal e L:ℝ) := by rw [hy,hMass]; exact H
    exact_mod_cast H'
  have hMargT (e : X) : listSampleMarginal e T=y e.val := (hMarg e).trans (min_eq_left (hY e))
  have hLR : R.length=T.length := List.length_map _
  have hRO (a : SamplingAtom E) (ha : a∈R) :
      (0≤a.1 ∧ Matching ed a.2) ∧ Disjoint a.2 S ∧ (planeTouchSet ed S a.2).card≤1 := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have H := contractPlane_matching_lifts ed S b.2 (hV b hb).2
    exact ⟨⟨(hV b hb).1,H.1⟩,H.2⟩
  have hR : SamplingListProbability ed R :=
    ⟨fun a ha=>(hRO a ha).1,(sampling_lift_list_total f T).trans hT⟩
  have hYR (e : E) (he : e∉S) : (listSampleMarginal e R:ℝ)=edgeMass ed x e := by
    have HH := (sampling_lift_list_marginal f T (⟨e,he⟩ : X)).trans (hMargT ⟨e,he⟩)
    change listSampleMarginal e R=y e at HH
    rw [HH,hy]
  obtain ⟨hM,hMN,hExact,hGrid⟩ := sampling_plane_rational_restore_exact ed x S k hx hne hS
    P hK R y hR (fun a ha=>(hRO a ha).2.1) (fun a ha _=>(hRO a ha).2.2) hYR hy hLine
  have hCard : Fintype.card X+S.card=Fintype.card E := by
    unfold X
    rw [Fintype.card_subtype_compl,Fintype.card_coe]
    have H := Finset.card_le_univ S
    omega
  change T.length≤L.length+Fintype.card X at hLen
  change M.length≤R.length+S.card at hMN
  refine ⟨hM,by omega,hExact,?_⟩
  intro D hYD hLD
  apply hGrid D (fun e _=>hYD e)
  apply sampling_lift_list_grid f T D
  unfold T samplingSortedClip
  apply denominatorGrid_thinMany
  · exact hLD
  · intro e _
    change denominatorGrid D (min (y e.val) (listSampleMarginal e L))
    rw [min_eq_left (hY e)]
    exact hYD e.val
end

#print axioms sampling_restore_contracted_list_correct
end FKS
