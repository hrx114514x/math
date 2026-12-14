import Suite.FKSSamplingPlaneExecutableMass
import Suite.FKSSamplingPlaneKernelAssemble

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

theorem sampling_list_filter_partition (L : List (SamplingAtom E))
    (P : Finset E→Prop) [DecidablePred P] :
    (∀ e,listSampleMarginal e (L.filter (fun m=>P m.2))+
      listSampleMarginal e (L.filter (fun m=>¬P m.2))=listSampleMarginal e L) ∧
    (L.filter (fun m=>P m.2)).length+(L.filter (fun m=>¬P m.2)).length=L.length := by
  induction L with
  | nil => simp [listSampleMarginal,LeanSuite.SamplingThinning.marginal]
  | cons a L ih =>
    let A := L.filter (fun m=>P m.2)
    let B := L.filter (fun m=>¬P m.2)
    change (∀ e,listSampleMarginal e A+listSampleMarginal e B=listSampleMarginal e L) ∧
      A.length+B.length=L.length at ih
    by_cases h : P a.2
    · have hA : ((a::L).filter (fun m=>P m.2))=a::A := by simp [A,List.filter_cons,h]
      have hB : ((a::L).filter (fun m=>¬P m.2))=B := by simp [B,List.filter_cons,h]
      rw [hA,hB]
      constructor
      · intro e
        have H := ih.1 e
        change (if e∈a.2 then a.1 else 0)+listSampleMarginal e A+listSampleMarginal e B =
          (if e∈a.2 then a.1 else 0)+listSampleMarginal e L
        linarith only [H]
      · simp only [List.length_cons]
        have H := ih.2
        omega
    · have hA : ((a::L).filter (fun m=>P m.2))=A := by simp [A,List.filter_cons,h]
      have hB : ((a::L).filter (fun m=>¬P m.2))=a::B := by simp [B,List.filter_cons,h]
      rw [hA,hB]
      constructor
      · intro e
        have H := ih.1 e
        change listSampleMarginal e A+((if e∈a.2 then a.1 else 0)+listSampleMarginal e B) =
          (if e∈a.2 then a.1 else 0)+listSampleMarginal e L
        linarith only [H]
      · simp only [List.length_cons]
        have H := ih.2
        omega

theorem list_marginal_nonnegative_of_admissible (valid : Finset E→Prop) (L : List (SamplingAtom E))
    (hL : admissible valid L) (e : E) : 0≤listSampleMarginal e L := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    have HA := (hL a List.mem_cons_self).1
    exact add_nonneg (ite_nonneg HA le_rfl) (ih (fun p hp=>hL p (List.mem_cons_of_mem _ hp)))

/-- A deterministic rational ordinary plane restoration on a sparse
list. At most one split per plane line is added and the common grid
is unchanged. The physical available lines and full/partial budgets
are computed and verified directly. -/
theorem sampling_plane_rational_restore_exact (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (k : ℕ) (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty) (hS : S.Nonempty)
    (P : SupportedPlane (fun e : ↥S=>ed e.val) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (L : List (SamplingAtom E)) (y : E→ℚ) (hp : SamplingListProbability ed L)
    (hOutside : ∀ a∈L,Disjoint a.2 S)
    (hUnique : ∀ a∈L,0<a.1→(planeTouchSet ed S a.2).card≤1)
    (hMass : ∀ e∉S,(listSampleMarginal e L:ℝ)=edgeMass ed x e)
    (hy : ∀ e,(y e:ℝ)=edgeMass ed x e)
    (hLine : ∀ e∈S,(k:ℝ)*(rankFactor k-∑ j∈S,x j)≤edgeMass ed x e) :
    let M := samplingPlaneRationalRestore ed S L y
    SamplingListProbability ed M ∧ M.length≤L.length+S.card ∧
      (∀ e,listSampleMarginal e M=y e) ∧
      ∀ D, (∀ e∈S,denominatorGrid D (y e))→(∀ a∈L,denominatorGrid D a.1) →
        ∀ a∈M,denominatorGrid D a.1 := by
  classical
  intro M
  let F := samplingPlaneFreePart ed S L
  let N := samplingPlaneNotFreePart ed S L
  let B := samplingPlaneBase ed S L
  let β := rankFactor k-∑ e∈S,x e
  have HN (a : SamplingAtom E) (ha : a∈N) : a∈L := (List.mem_filter.mp ha).1
  have HF (a : SamplingAtom E) (ha : a∈F) : a∈L := (List.mem_filter.mp ha).1
  have hPick (a : SamplingAtom E) (_ : a∈N) (e : E) (he : samplingPlanePickPart ed S a.2=some e) :
      e∈S := (sampling_plane_pick_available ed S a.2 e he).1
  have hB : admissible (Matching ed) B := by
    apply place_partial_admissible
    · exact fun a ha=>hp.1 a (HN a ha)
    · intro a ha e he
      exact plane_available_insert_matching ed a.2 e (hp.1 a (HN a ha)).2
        (sampling_plane_pick_available ed S a.2 e he).2
  have hF : admissible (fun a=>Matching ed a ∧ ∀ e∈S,e∉a ∧ Matching ed (insert e a)) F := by
    intro a ha
    have hMem := HF a ha
    have hAvailable : samplingPlaneAvailable ed S a.2=S := of_decide_eq_true (List.mem_filter.mp ha).2
    refine ⟨(hp.1 a hMem).1,(hp.1 a hMem).2,?_⟩
    intro e hs
    have HA : planeLineAvailable ed a.2 e := (Finset.mem_filter.mp (hAvailable.symm ▸ hs)).2
    exact ⟨fun h=>Finset.disjoint_left.mp (hOutside a hMem) h hs,
      plane_available_insert_matching ed a.2 e (hp.1 a hMem).2 HA⟩
  obtain ⟨hPart,hFull⟩ := sampling_plane_executable_mass_budgets ed x S k hx hne hS P hK L hp hOutside hUnique hMass
  change (samplingPlaneFullMass ed S L:ℝ)≤discount k*β at hFull
  have hSumB : (∑ e∈S,listSampleMarginal e B)=samplingPlanePartialMass ed S L :=
    (place_partial_slot_sum (samplingPlanePickPart ed S) N S hPick (fun a ha=>hOutside a (HN a ha))).trans
      (sampling_plane_partial_chosen_mass ed S L)
  have hBelow (e : E) (he : e∈S) : listSampleMarginal e B≤y e := by
    have H := Finset.single_le_sum (fun j _=>list_marginal_nonnegative_of_admissible _ B hB j) he
    rw [hSumB] at H
    have H' : (listSampleMarginal e B:ℝ)≤(samplingPlanePartialMass ed S L:ℝ) := by exact_mod_cast H
    have HR := H'.trans (hPart.trans (hLine e he))
    rw [← hy] at HR
    exact_mod_cast HR
  have hTotal : samplingPlaneFullMass ed S L+samplingPlanePartialMass ed S L+total F=1 :=
    (sampling_plane_three_mass_partition ed S hS L).trans hp.2
  have hSumY : (∑ e∈S,(y e:ℝ))=1-discount k*β := by
    simp_rw [hy]
    exact plane_line_discount_total ed x S k P hK
  have hCap : (∑ e∈S,(y e-listSampleMarginal e B))≤total F := by
    rw [Finset.sum_sub_distrib,hSumB]
    have HT := congrArg (fun v : ℚ=>(v:ℝ)) hTotal
    push_cast at HT
    have HS : ((∑ e∈S,y e:ℚ):ℝ)=1-discount k*β := by push_cast; exact hSumY
    have H : ((∑ e∈S,y e:ℚ):ℝ)-(samplingPlanePartialMass ed S L:ℝ)≤(total F:ℝ) :=
      by linarith only [HT,HS,hFull]
    exact_mod_cast H
  obtain ⟨hV,hT,hLen,hInside,hOther⟩ := fillPlaneRemainder_exact (Matching ed) S y B F hB hF hBelow hCap
  have ⟨hMpart,hLpart⟩ := sampling_list_filter_partition L (fun a=>samplingPlaneAvailable ed S a=S)
  change F.length+N.length=L.length at hLpart
  change ∀ e,listSampleMarginal e F+listSampleMarginal e N=listSampleMarginal e L at hMpart
  have hBB : B.length=N.length := List.length_map _
  have hBT : total B=total N := place_partial_same_total _ _
  have hTF : total F+total N=total L :=
    sampling_list_partition_totals L (fun a=>samplingPlaneAvailable ed S a=S)
  change total M=total B+total F at hT
  change M.length≤B.length+F.length+S.card at hLen
  refine ⟨⟨hV,?_⟩,by omega,?_,?_⟩
  · change total M=1
    rw [hT,hBT,add_comm,hTF]
    exact hp.2
  · intro e
    by_cases he : e∈S
    · exact hInside e he
    · have HE := hOther e he
      change listSampleMarginal e M=listSampleMarginal e B+listSampleMarginal e F at HE
      have HB : listSampleMarginal e B=listSampleMarginal e N :=
        place_partial_preserves_outside _ N S hPick e he
      rw [HB,add_comm] at HE
      exact HE.trans ((hMpart e).trans (by exact_mod_cast (hMass e he).trans (hy e).symm))
  · intro D hY hGrid
    apply fillPlaneRemainder_grid S y B F D hY _ (fun a ha=>hGrid a (HF a ha))
    exact place_partial_same_grid _ N D (fun a ha=>hGrid a (HN a ha))
end

#print axioms sampling_plane_rational_restore_exact
end FKS
