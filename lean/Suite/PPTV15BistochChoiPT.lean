import Suite.PPTV15BistochChoiSum

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "K" => (Σ i,H i)

theorem ptLabel_add_explicit {A B : Type} (X Y : Matrix (A×B) (A×B) ℂ) :
    ptLabel (X+Y)=ptLabel X+ptLabel Y := rfl

theorem ptLabel_sum_explicit {I A B : Type} (s : Finset I)
    (X : I→Matrix (A×B) (A×B) ℂ) : ptLabel (∑ i∈s,X i)=∑ i∈s,ptLabel (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,ptLabel_add_explicit,ih]

theorem pairBlockLift_ptWord (i j : I) (A : Matrix (H i×H j) (H i×H j) ℂ) :
    ptWord (pairBlockLift H i j A)=pairBlockLift H i j (ptWord A) := by
  ext p q
  by_cases h : p∈Set.range (pairBlockEmbed H i j) ∧ q∈Set.range (pairBlockEmbed H i j)
  · obtain ⟨⟨p',rfl⟩,⟨q',rfl⟩⟩ := h
    change pairBlockLift H i j A (pairBlockEmbed H i j (p'.1,q'.2))
      (pairBlockEmbed H i j (q'.1,p'.2))=_
    rw [pairBlockLift_entry_on,pairBlockLift_entry_on]
    rfl
  · obtain h0 := not_and_or.mp h
    rw [pairBlockLift_entry_off H i j _ p q h0]
    apply pairBlockLift_entry_off
    apply not_and_or.mp
    intro e
    have e1 := (in_range_pairBlock H i j _).mp e.1
    have e2 := (in_range_pairBlock H i j _).mp e.2
    exact h ⟨(in_range_pairBlock H i j p).mpr ⟨e1.1,e2.2⟩,
      (in_range_pairBlock H i j q).mpr ⟨e2.1,e1.2⟩⟩

theorem pairBlockLift_ptLabel (i j : I) (A : Matrix (H i×H j) (H i×H j) ℂ) :
    ptLabel (pairBlockLift H i j A)=pairBlockLift H i j (ptLabel A) := by
  ext p q
  by_cases h : p∈Set.range (pairBlockEmbed H i j) ∧ q∈Set.range (pairBlockEmbed H i j)
  · obtain ⟨⟨p',rfl⟩,⟨q',rfl⟩⟩ := h
    change pairBlockLift H i j A (pairBlockEmbed H i j (q'.1,p'.2))
      (pairBlockEmbed H i j (p'.1,q'.2))=_
    rw [pairBlockLift_entry_on,pairBlockLift_entry_on]
    rfl
  · obtain h0 := not_and_or.mp h
    rw [pairBlockLift_entry_off H i j _ p q h0]
    apply pairBlockLift_entry_off
    apply not_and_or.mp
    intro e
    have e1 := (in_range_pairBlock H i j _).mp e.1
    have e2 := (in_range_pairBlock H i j _).mp e.2
    exact h ⟨(in_range_pairBlock H i j p).mpr ⟨e2.1,e1.2⟩,
      (in_range_pairBlock H i j q).mpr ⟨e1.1,e2.2⟩⟩

/-- PSD and both partial-transpose symmetries of the true full Choi
matrix follow from the actual block embeddings of the local maps. -/
theorem assembled_choi_both_pt
    (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ)
    (hG : ∀ i j, (PPTChoi.choi (G i j)).PosSemidef)
    (hW : ∀ i j, ptWord (PPTChoi.choi (G i j))=PPTChoi.choi (G i j))
    (hL : ∀ i j, ptLabel (PPTChoi.choi (G i j))=PPTChoi.choi (G i j)) :
    (PPTChoi.choi (assembledBlockLinearMap H G)).PosSemidef ∧
      ptWord (PPTChoi.choi (assembledBlockLinearMap H G))=PPTChoi.choi (assembledBlockLinearMap H G) ∧
      ptLabel (PPTChoi.choi (assembledBlockLinearMap H G))=PPTChoi.choi (assembledBlockLinearMap H G) := by
  refine ⟨assembled_choi_psd H G hG,?_,?_⟩
  · rw [assembled_choi_eq_sum,ptWord_sum]
    simp only [pairBlockLift_ptWord,hW]
  · rw [assembled_choi_eq_sum,ptLabel_sum_explicit]
    simp only [pairBlockLift_ptLabel,hL]

#print axioms assembled_choi_both_pt
end
end LeanSuite.PPTSlot
