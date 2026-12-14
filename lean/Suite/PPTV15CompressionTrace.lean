import Suite.PPTV15CompressionBound

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I D J : Type} [Fintype I] [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J]
local notation "W" => D→ℂ
local notation "form" => LeanSuite.GlueV10.form

theorem diagonal_form_single (X : Matrix J J ℂ) (i : J) :
    form X (Pi.single i 1) (Pi.single i 1)=X i i := by
  have h : star (Pi.single i (1:ℂ) : J→ℂ)=(Pi.single i (1:ℂ) : J→ℂ) := by
    ext j
    by_cases e : j=i <;> simp [e,Pi.single_apply]
  rw [LeanSuite.GlueV10.form,h,single_one_dotProduct,Matrix.mulVec_single_one]
  rfl

theorem trace_compression_exact (X : Matrix D D ℂ) (E : Matrix D J ℂ) :
    (Eᴴ*X*E).trace.re = ∑ j, (form X (fun d => E d j) (fun d => E d j)).re := by
  rw [Matrix.trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply,← diagonal_form_single (Eᴴ*X*E) j,LeanSuite.GlueV10.pullback_form,
    Matrix.mulVec_single_one]
  rfl

/-- A literal compression of X by the fixed basis columns E does not
need an isometry. Any fixed spanning tensor list with small PSD
quadratic forms gives an explicit trace bound after compression. -/
theorem trace_compression_via_generators (X : Matrix D D ℂ) (hX : X.PosSemidef)
    (E : Matrix D J ℂ) (v : I→W) (c : J→I→ℂ)
    (hE : ∀ j, (fun d => E d j)=∑ i,c j i•v i)
    (K : ℝ) (hK : ∀ i, (form X (v i) (v i)).re≤K) :
    (Eᴴ*X*E).trace.re ≤
      ((Fintype.card I:ℝ)*(∑ j, ∑ i, ‖c j i‖^2))*K := by
  rw [trace_compression_exact]
  calc
    _ ≤ ∑ j, (Fintype.card I:ℝ) * ∑ i, ‖c j i‖^2 * (form X (v i) (v i)).re := by
      apply Finset.sum_le_sum
      intro j _
      rw [hE]
      exact psd_quad_fincomb X hX v (c j)
    _ ≤ ∑ j, (Fintype.card I:ℝ) * ∑ i, ‖c j i‖^2 * K := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hK i) (by positivity))
    _ = ∑ j, ((Fintype.card I:ℝ)*(∑ i, ‖c j i‖^2))*K := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      ring
    _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum]

#print axioms trace_compression_via_generators
end
end LeanSuite.PPTSlot
