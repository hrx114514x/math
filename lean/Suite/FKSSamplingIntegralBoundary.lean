import Suite.FKSSamplingTightBoundary

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- The exact preliminary null-direction update introduces only the integral
pivot slope as a new common denominator factor. -/
theorem sampling_integral_direction_boundary (A : I → E → ℤ) (b : I → ℤ)
    (x : E → ℚ) (X d : E → ℤ) (D B : ℤ) (hD : 0 < D)
    (hX : ∀ e, x e = (X e : ℚ) / (D : ℚ))
    (hA : ∀ i e, |A i e| ≤ 1) (hd : ∀ e, |d e| ≤ B)
    (i : I) (hSlope : 0 < ∑ e, A i e * d e) :
    let r := ∑ e, A i e * d e
    let k := b i * D - ∑ e, A i e * X e
    let s := (b i : ℚ) - samplingRowValue (fun i e => (A i e : ℚ)) x i
    0 < D*r ∧ D*r ≤ D*((Fintype.card E : ℤ)*B) ∧
    ∀ e, x e + s/(r : ℚ)*(d e : ℚ) =
       ((r*X e+k*d e : ℤ) : ℚ)/((D*r : ℤ) : ℚ) := by
  classical
  intro r k s
  have hr : 0 < r := hSlope
  have hDq : (0:ℚ)<D := by exact_mod_cast hD
  have hrq : (0:ℚ)<r := by exact_mod_cast hr
  have hS : s = (k : ℚ)/(D : ℚ) := by
    unfold s k
    simp only [samplingRowValue,hX,← mul_div_assoc,← Finset.sum_div,Int.cast_sub,
      Int.cast_mul,Int.cast_sum]
    field_simp [hDq.ne']
  have hB (e : E) : A i e * d e ≤ B := calc
    _ ≤ |A i e * d e| := le_abs_self _
    _ = |A i e| * |d e| := abs_mul _ _
    _ ≤ 1 * |d e| := mul_le_mul_of_nonneg_right (hA i e) (abs_nonneg _)
    _ ≤ B := by simpa using hd e
  have hR : r ≤ (Fintype.card E : ℤ)*B := by
    unfold r
    simpa using (Finset.sum_le_sum (fun e _ => hB e) :
      (∑ e : E, A i e*d e) ≤ ∑ _e : E, B)
  refine ⟨mul_pos hD hr,mul_le_mul_of_nonneg_left hR hD.le,?_⟩
  intro e
  rw [hX,hS]
  push_cast
  field_simp [hDq.ne',hrq.ne'] <;> ring

#print axioms sampling_integral_direction_boundary
end
end FKS
