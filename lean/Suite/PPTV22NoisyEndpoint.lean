import Suite.PPTV22Depolarization
import Suite.PPTV22FilledBlocks

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "Ch" => M →ₗ[ℂ] M
local notation "J" => PPTChoi.choi
local notation "C" => Matrix (A×A) (A×A) ℂ

theorem one_productSeparable : productSeparable (1:C) := by
  rw [← Matrix.one_kronecker_one]
  exact psd_kronecker_productSeparable (1:M) (1:M) Matrix.PosSemidef.one Matrix.PosSemidef.one

theorem depolarize_choi_separable : productSeparable (J (depolarizeMap : Ch)) := by
  rw [depolarizeMap_choi]
  let d : ℝ := Fintype.card A
  have irr : ((Fintype.card A:ℂ)⁻¹)=(d⁻¹:ℝ) := by simp [d]
  rw [irr]
  exact productSeparable_nonneg_smul _ one_productSeparable _ (by positivity)

theorem positive_choi_noise (G : Ch) (p : (J G).PosSemidef) (t : ℝ) (t0 : 0≤t) (t1 : t<1) :
    (J ((t:ℂ)•G+((1-t:ℝ):ℂ)•depolarizeMap)).PosDef := by
  rw [choi_add_linear,choi_smul_linear,choi_smul_linear,depolarizeMap_choi,smul_smul]
  let d : ℝ := Fintype.card A
  have e : ((1-t:ℝ):ℂ)*(Fintype.card A:ℂ)⁻¹=(((1-t)*d⁻¹:ℝ):ℂ) := by push_cast; rfl
  rw [e]
  apply Matrix.PosDef.posSemidef_add
  · exact LeanSuite.GlueV10.real_smul_psd t t0 p
  · rw [Matrix.smul_one_eq_diagonal]
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    apply Complex.pos_iff.mpr
    constructor
    · simp only [Complex.ofReal_re]
      have hd : 0<d := by dsimp [d]; positivity
      exact mul_pos (sub_pos.mpr t1) (inv_pos.mpr hd)
    · simp

theorem noisy_power_EB (G : Ch) (hT : ∀ X, (G X).trace=X.trace) (hU : G 1=1)
    (t : ℝ) (t0 : 0≤t) (t1 : t≤1) (n : ℕ)
    (he : productSeparable (J (iterPositive G n))) :
    productSeparable (J (iterPositive ((t:ℂ)•G+((1-t:ℝ):ℂ)•depolarizeMap) n)) := by
  rw [Complex.ofReal_sub,Complex.ofReal_one,depolarize_mix_powers G (t:ℂ) hT hU,choi_add_linear,
    choi_smul_linear,choi_smul_linear,← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub]
  exact productSeparable_add _ _ (productSeparable_nonneg_smul _ he _ (pow_nonneg t0 _))
    (productSeparable_nonneg_smul _ depolarize_choi_separable _
      (sub_nonneg.mpr (pow_le_one₀ t0 t1)))

#print axioms positive_choi_noise
#print axioms noisy_power_EB
end
end LeanSuite.PPTSlot
