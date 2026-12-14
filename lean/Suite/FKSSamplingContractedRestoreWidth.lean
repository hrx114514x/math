import Suite.FKSSamplingPlaneRestoreWidth
import Suite.FKSSamplingOracleClipTraceWidth
import Suite.FKSSamplingPlaneListLift

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- Both actual scalar traces at one contracted return: one-sided clip,
followed by placing lines in the actual free/partial partition. -/
def samplingRestoreContractedAmounts (ed : E→Finset V) (S : Finset E) (y : E→ℚ)
    (L : List (SamplingAtom {e : E // e∉S})) : List ℚ :=
  let f : {e : E // e∉S} ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let C := samplingSortedClipCharged (fun e : {e : E // e∉S}=>y e.val) L
  C.amounts++(samplingPlaneRationalRestoreCharged ed S (samplingLiftList f C.value) y).amounts

theorem sampling_restore_contracted_amounts_width (ed : E→Finset V) (x : E→ℝ)
    (S : Finset E) (k : ℕ) (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty) (hS : S.Nonempty)
    (P : SupportedPlane (fun e : ↥S=>ed e.val) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (L : List (SamplingAtom {e : E // e∉S})) (y : E→ℚ)
    (hp : SamplingListProbability (fun e : {e : E // e∉S}=>contractPlaneEdge ed S e.val) L)
    (hMass : ∀ e : {e : E // e∉S},(listSampleMarginal e L:ℝ)=
      discount (contractPlaneEdge ed S e.val).card*x e.val)
    (hy : ∀ e,(y e:ℝ)=edgeMass ed x e)
    (hLine : ∀ e∈S,(k:ℝ)*(rankFactor k-∑ j∈S,x j)≤edgeMass ed x e) :
    ∀ D, (∀ e,denominatorGrid D (y e)∧y e≤1)→(∀ a∈L,denominatorGrid D a.1) →
      ∀ z∈samplingRestoreContractedAmounts ed S y L,denominatorGrid D z∧0≤z∧z≤1 := by
  classical
  intro D hyG hGrid z hz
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

  have hTG : ∀ a∈T,denominatorGrid D a.1 := by
    unfold T samplingSortedClip
    apply denominatorGrid_thinMany
    · exact hGrid
    · intro e _
      change denominatorGrid D (min (y e.val) (listSampleMarginal e L))
      rw [min_eq_left (hY e)]
      exact (hyG e.val).1
  let C := samplingSortedClipCharged (fun e : X=>y e.val) L
  have hCT : C.value=T := sampling_sorted_clip_charged_result _ _
  change z∈C.amounts++(samplingPlaneRationalRestoreCharged ed S (samplingLiftList f C.value) y).amounts at hz
  rcases List.mem_append.mp hz with hz|hz
  · exact sampling_sorted_clip_charged_width E' (fun e : X=>y e.val) L D hp hGrid
      (fun e=>⟨(hyG e.val).1,hy0 e.val⟩) z hz
  · rw [hCT] at hz
    exact sampling_plane_restore_amounts_width ed x S k hx hne hS P hK R y hR
      (fun a ha=>(hRO a ha).2.1) (fun a ha _=>(hRO a ha).2.2) hYR hy hLine D
      (fun e _=>hyG e) (sampling_lift_list_grid f T D hTG) z hz

#print axioms sampling_restore_contracted_amounts_width
end FKS
