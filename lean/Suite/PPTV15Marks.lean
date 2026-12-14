import Suite.PPTV15SlotOps
import Suite.PPTV15Budget

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section
variable {R B F : Type} [Fintype B] [Fintype F] [DecidableEq R] [DecidableEq F]

def active (P : F → Matrix B B ℂ) (v : Tensor R B) (r : R) (i : F) : Prop :=
  slotAct r (P i) v ≠ 0

def conflict (P : F → Matrix B B ℂ) (v : Tensor R B) (r t : R) : Prop :=
  r ≠ t ∧ ∃ i j, active P v r i ∧ active P v t j ∧ slotAct t (P j) (slotAct r (P i) v) = 0

theorem conflict_symmetric (P : F → Matrix B B ℂ) (v : Tensor R B) :
    Symmetric (conflict P v) := by
  rintro r t ⟨n,i,j,hi,hj,h⟩
  refine ⟨n.symm,j,i,hj,hi,?_⟩
  simpa only [slotAct_comm n (P i) (P j) v] using h

noncomputable def markSet (P : F → Matrix B B ℂ) (v : Tensor R B) (T : Finset R) : Finset (R×F) := by
  classical
  exact (T.product Finset.univ).filter (fun p => active P v p.1 p.2)

@[simp] theorem mem_markSet {P : F → Matrix B B ℂ} {v : Tensor R B} {T : Finset R} {r : R} {i : F} :
    (r,i) ∈ markSet P v T ↔ r ∈ T ∧ active P v r i := by
  classical
  simp [markSet]

theorem markSet_bound (P : F → Matrix B B ℂ) (v : Tensor R B) (T : Finset R) :
    (markSet P v T).card ≤ T.card*Fintype.card F := by
  classical
  unfold markSet
  have ec : (T.product (Finset.univ : Finset F)).card = T.card*Fintype.card F :=
    Finset.card_product T (Finset.univ : Finset F)
  exact (Finset.card_filter_le _ _).trans (le_of_eq ec)

noncomputable def neighborWitness (P : F → Matrix B B ℂ) (v : Tensor R B)
    (T : Finset R) (r : R) (i : F) : Finset R := by
  classical
  exact T.filter fun t => r ≠ t ∧ active P v r i ∧
    ∃ j, active P v t j ∧ slotAct t (P j) (slotAct r (P i) v) = 0

theorem mem_neighborWitness {P : F → Matrix B B ℂ} {v : Tensor R B}
    {T : Finset R} {r t : R} {i : F} :
    t ∈ neighborWitness P v T r i ↔ t∈T ∧ r ≠ t ∧ active P v r i ∧
      ∃ j, active P v t j ∧ slotAct t (P j) (slotAct r (P i) v) = 0 := by
  classical simp [neighborWitness]

theorem conflict_is_union (P : F → Matrix B B ℂ) (v : Tensor R B)
    (T : Finset R) (r : R) :
    (by classical exact T.filter (conflict P v r)) =
      Finset.univ.biUnion (neighborWitness P v T r) := by
  classical
  ext t
  simp only [Finset.mem_filter,Finset.mem_biUnion,Finset.mem_univ,true_and,
    conflict,mem_neighborWitness]
  constructor
  · rintro ⟨hT,hn,i,j,hi,hj,hz⟩
    exact ⟨i,hT,hn,hi,j,hj,hz⟩
  · rintro ⟨i,hT,hn,hi,j,hj,hz⟩
    exact ⟨hT,hn,i,j,hi,hj,hz⟩

theorem marked_choice_of_high_degree (P : F → Matrix B B ℂ) (v : Tensor R B)
    [Nonempty F] (T : Finset R) (r : R) (d : ℕ)
    (h : Fintype.card F*d ≤ (by classical exact T.filter (conflict P v r) : Finset R).card) :
    ∃ i : F, d ≤ (neighborWitness P v T r i).card := by
  rw [conflict_is_union] at h
  exact large_union_has_large_fiber _ _ h

/-- The finite resource decreases by at least the number of covered
neighbor conflicts, and the residual tensor is nonzero whenever the
selected mark has at least one such neighbor. -/
theorem deletion_budget (P : F → Matrix B B ℂ) (v : Tensor R B)
    (T : Finset R) (r : R) (i : F) :
    let w := slotAct r (P i) v
    (neighborWitness P v T r i).card + (markSet P w (T.erase r)).card ≤ (markSet P v T).card ∧
    (0 < (neighborWitness P v T r i).card → w ≠ 0) := by
  classical
  intro w
  let M := markSet P v T
  let N := markSet P w (T.erase r)
  have nm : N ⊆ M := by
    rintro ⟨t,j⟩ ht
    have ⟨hh,hj⟩ := mem_markSet.mp ht
    have ⟨ne,hT⟩ := Finset.mem_erase.mp hh
    exact mem_markSet.mpr ⟨hT,slotAct_mark_monotone ne.symm _ _ _ hj⟩
  have inc : neighborWitness P v T r i ⊆ (M \ N).image Prod.fst := by
    intro t ht
    obtain ⟨hT,ne,_,j,hJ,hz⟩ := mem_neighborWitness.mp ht
    refine Finset.mem_image.mpr ⟨(t,j),Finset.mem_sdiff.mpr ⟨mem_markSet.mpr ⟨hT,hJ⟩,?_⟩,rfl⟩
    intro hh
    exact (mem_markSet.mp hh).2 hz
  have hc := (Finset.card_le_card inc).trans Finset.card_image_le
  have hcard := Finset.card_sdiff nm
  have hNle : N.card ≤ M.card := Finset.card_le_card nm
  change (neighborWitness P v T r i).card + N.card ≤ M.card ∧ _
  refine ⟨by omega,?_⟩
  intro hp
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hp
  exact (mem_neighborWitness.mp ht).2.2.1

#print axioms deletion_budget
end
end LeanSuite.PPTSlot
