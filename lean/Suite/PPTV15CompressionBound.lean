import Suite.PPTV15FormBound
import Suite.PPTActivationWitness

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]
local notation "M" => Matrix D D ℂ
local notation "W" => D→ℂ
local notation "form" => LeanSuite.GlueV10.form

theorem quadSize_fincomb (v : I→W) (c : I→ℂ) :
    quadSize (∑ i, c i • v i) ≤ (Fintype.card I:ℝ) * ∑ i, ‖c i‖^2 * quadSize (v i) := by
  unfold quadSize
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Complex.sq_norm]
  calc
    _ ≤ ∑ d, (Fintype.card I:ℝ)*∑ i, ‖c i*v i d‖^2 := by
      apply Finset.sum_le_sum
      intro d _
      simpa using PPTActivationWitness.support_bound (fun i => c i*v i d) Finset.univ
        (fun _ h => False.elim (h (Finset.mem_univ _)))
    _ = _ := by
      simp_rw [norm_mul,mul_pow,← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]

/-- Actual PSD quadratic form bound on an arbitrary fixed finite
generating family, used for the source's trace-after-compression step.
No orthonormality or independent-column hypothesis is needed. -/
theorem psd_quad_fincomb (X : M) (hX : X.PosSemidef) (v : I→W) (c : I→ℂ) :
    (form X (∑ i,c i•v i) (∑ i,c i•v i)).re ≤
      (Fintype.card I:ℝ) * ∑ i, ‖c i‖^2 * (form X (v i) (v i)).re := by
  let B := hX.sqrt
  have he : Bᴴ*1*B=X := by
    rw [Matrix.mul_one,(show Bᴴ=B from hX.posSemidef_sqrt.isHermitian)]
    simpa [pow_two,B] using hX.sq_sqrt
  have hf (x : W) : (form X x x).re=quadSize (B*ᵥx) := by
    rw [← he,LeanSuite.GlueV10.pullback_form,form_one_real,Complex.ofReal_re]
  simp_rw [hf]
  have H : B*ᵥ(∑ i,c i•v i)=∑ i,c i•(B*ᵥv i) := by
    simp only [← Matrix.mulVecLin_apply,map_sum,map_smul]
  rw [H]
  exact quadSize_fincomb _ c

#print axioms psd_quad_fincomb
end
end LeanSuite.PPTSlot
