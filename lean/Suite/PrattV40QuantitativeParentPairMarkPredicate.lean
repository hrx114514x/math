import Suite.PrattV40QuantitativeFullPairMarkMembership
import Suite.PrattV40QuantitativeActualTargetUnionSetup
import Suite.PrattV40QuantitativeActualCompleteAssignmentBudget

namespace QuantitativePratt
open Classical
noncomputable section

def sourceParentPivotDigit {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (b : Pratt.PrattFKLState P) (p : P) : Fin p.val :=
  ⟨normalizedFKLState b p,(normalizedFKLState_bounds hP b p).2⟩

def sourceOrderedParentPairIndex {P : Finset ℕ} {T : Finset ℕ}
    (p q : P) (hp : p.val ∈ T) (hq : q.val ∈ T) (hne : p ≠ q) :
    orderedDistinctPrimeGrid T :=
  ⟨(p.val,q.val),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,
    fun h => hne (Subtype.ext h)⟩⟩

def sourceIsParentMarkedPair {P T : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (b : Pratt.PrattFKLState P)
    (M : ∀ e : orderedDistinctPrimeGrid T,Finset (Fin e.val.1 × Fin e.val.2)) (p q : P) : Prop :=
  if h : p.val ∈ T ∧ q.val ∈ T ∧ p ≠ q then
    (sourceParentPivotDigit hP b p,sourceParentPivotDigit hP b q) ∈
      M (sourceOrderedParentPairIndex p q h.1 h.2.1 h.2.2)
  else False

theorem sourceIsParentMarkedPair_known {P T : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (b : Pratt.PrattFKLState P)
    (M : ∀ e : orderedDistinctPrimeGrid T,Finset (Fin e.val.1 × Fin e.val.2)) (p q : P)
    (hp : p.val ∈ T) (hq : q.val ∈ T) (hne : p ≠ q) :
    sourceIsParentMarkedPair hP b M p q ↔
      (sourceParentPivotDigit hP b p,sourceParentPivotDigit hP b q) ∈
        M (sourceOrderedParentPairIndex p q hp hq hne) := by
  rw [sourceIsParentMarkedPair,dif_pos ⟨hp,hq,hne⟩]

theorem sourceActualParentMarkedPair_symm {Ω : Type*} (G : Finset Ω) (ρ : Ω → ℝ)
    (C : ℕ → Ω → ℕ) (J : ℕ) {P T : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (hT : ∀ p ∈ T,p.Prime) (b : Pratt.PrattFKLState P) (p q : P) :
    sourceIsParentMarkedPair hP b (sourceFullPairClockMarks T hT G ρ C J) p q ↔
      sourceIsParentMarkedPair hP b (sourceFullPairClockMarks T hT G ρ C J) q p := by
  by_cases hp : p.val ∈ T
  · by_cases hq : q.val ∈ T
    · by_cases hne : p=q
      · subst q
        rfl
      · rw [sourceIsParentMarkedPair_known hP b _ p q hp hq hne,
          sourceIsParentMarkedPair_known hP b _ q p hq hp (Ne.symm hne)]
        exact sourceFullPairClockMarks_mem_swap T hT G ρ C J
          (sourceOrderedParentPairIndex p q hp hq hne) (sourceParentPivotDigit hP b p)
          (sourceParentPivotDigit hP b q)
    · simp [sourceIsParentMarkedPair,hq]
  · simp [sourceIsParentMarkedPair,hp]

#print axioms sourceActualParentMarkedPair_symm
end
end QuantitativePratt
