import Suite.FKSSamplingPlaneRestoreCharge
import Suite.FKSSamplingFillTraceWidth

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

theorem sampling_total_nonnegative_of_weights {L : List (SamplingAtom E)}
    (hL : ∀ a∈L,0≤a.1) : 0≤total L := by
  induction L with
  | nil => norm_num [total]
  | cons a L ih =>
    exact add_nonneg (hL a List.mem_cons_self) (ih (fun b hb=>hL b (List.mem_cons_of_mem _ hb)))

theorem sampling_one_weight_le_total {L : List (SamplingAtom E)}
    (hL : ∀ a∈L,0≤a.1) (a : SamplingAtom E) (ha : a∈L) : a.1≤total L := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    have hTail (p) (hp : p∈L) := hL p (List.mem_cons_of_mem _ hp)
    rcases List.mem_cons.mp ha with rfl|ha
    · exact le_add_of_nonneg_right (sampling_total_nonnegative_of_weights hTail)
    · exact (ih hTail ha).trans (le_add_of_nonneg_left (hL b List.mem_cons_self))

/-- Same computed free/base partitions as the executable restoration,
with bounded scalar amounts under the ordinary near-plane hypotheses. -/
theorem sampling_plane_restore_amounts_width (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (k : ℕ) (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty) (hS : S.Nonempty)
    (P : SupportedPlane (fun e : ↥S=>ed e.val) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (L : List (SamplingAtom E)) (y : E→ℚ) (hp : SamplingListProbability ed L)
    (hOutside : ∀ a∈L,Disjoint a.2 S)
    (hUnique : ∀ a∈L,0<a.1→(planeTouchSet ed S a.2).card≤1)
    (hMass : ∀ e∉S,(listSampleMarginal e L:ℝ)=edgeMass ed x e)
    (hy : ∀ e,(y e:ℝ)=edgeMass ed x e)
    (hLine : ∀ e∈S,(k:ℝ)*(rankFactor k-∑ j∈S,x j)≤edgeMass ed x e) :
    ∀ D, (∀ e∈S,denominatorGrid D (y e)∧y e≤1)→(∀ a∈L,denominatorGrid D a.1) →
      ∀ z∈(samplingPlaneRationalRestoreCharged ed S L y).amounts,denominatorGrid D z∧0≤z∧z≤1 := by
  classical
  intro D hYG hG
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

  have hBG : ∀ a∈B,denominatorGrid D a.1 :=
    place_partial_same_grid _ N D (fun a ha=>hG a (HN a ha))
  have hBT : total B=total N := place_partial_same_total _ _
  have hTF : total F+total N=total L :=
    sampling_list_partition_totals L (fun a=>samplingPlaneAvailable ed S a=S)
  have hBound : total B≤1 := by
    rw [hBT]
    have HF0 := sampling_total_nonnegative_of_weights (fun a ha=>(hF a ha).1)
    have hpT : total L=1 := hp.2
    rw [hpT] at hTF
    linarith
  have hF1 (a : SamplingAtom E) (ha : a∈F) : a.1≤1 :=
    (sampling_one_weight_le_total (fun b hb=>(hp.1 b hb).1) a (HF a ha)).trans hp.2.le
  exact sampling_fill_plane_remainder_charged_width S y B F D
    (fun e he=>⟨(hYG e he).1,hBelow e he,(hYG e he).2⟩)
    (fun a ha=>⟨hBG a ha,(hB a ha).1⟩) hBound
    (fun a ha=>⟨hG a (HF a ha),(hF a ha).1,hF1 a ha⟩)

#print axioms sampling_plane_restore_amounts_width
end FKS
