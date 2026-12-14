import Suite.PPTV15MeasurePrepare

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {I : Type} [Fintype I]
variable (H : I→Type) [∀ i,Fintype (H i)]

def normalizedTransition (D E : ∀ i, Matrix (H i) (H i) ℂ)
    (s : I→I→ℂ) (i j : I) (X : Matrix (H i) (H i) ℂ) : Matrix (H j) (H j) ℂ :=
  (s i j*((D i*X).trace/(D i).trace)/(E j).trace) • E j

/-- The actual row trace of the added measure-and-prepare
transitions fills exactly the missing input effect. -/
theorem normalizedTransition_row_trace (D E : ∀ i, Matrix (H i) (H i) ℂ)
    (s : I→I→ℂ) (nd : ∀ i, (D i).trace≠0) (ne : ∀ j, (E j).trace≠0)
    (rows : ∀ i, ∑ j,s i j=(D i).trace) (i : I) (X : Matrix (H i) (H i) ℂ) :
    ∑ j, (normalizedTransition H D E s i j X).trace=(D i*X).trace := by
  have e (j : I) : (normalizedTransition H D E s i j X).trace =
      s i j*((D i*X).trace/(D i).trace) := by
    rw [normalizedTransition,Matrix.trace_smul,smul_eq_mul,div_mul_cancel₀ _ (ne j)]
  simp_rw [e,← Finset.sum_mul]
  rw [rows]
  field_simp [nd i]

/-- The actual column sum on identity fills exactly the missing
output matrix; this is the source's unitality calculation. -/
theorem normalizedTransition_column_identity [∀ i,DecidableEq (H i)]
    (D E : ∀ i, Matrix (H i) (H i) ℂ)
    (s : I→I→ℂ) (nd : ∀ i, (D i).trace≠0) (ne : ∀ j, (E j).trace≠0)
    (cols : ∀ j, ∑ i,s i j=(E j).trace) (j : I) :
    (∑ i, normalizedTransition H D E s i j (1:Matrix (H i) (H i) ℂ))=E j := by
  have e (i : I) : normalizedTransition H D E s i j 1=(s i j/(E j).trace) • E j := by
    rw [normalizedTransition,Matrix.mul_one,div_self (nd i),mul_one]
  simp_rw [e,← Finset.sum_smul]
  have he : (∑ i, s i j/(E j).trace)=(∑ i,s i j)/(E j).trace :=
    (Finset.sum_div _ _ _).symm
  rw [he,cols,div_self (ne j),one_smul]

#print axioms normalizedTransition_row_trace
#print axioms normalizedTransition_column_identity
end
end LeanSuite.PPTSlot
