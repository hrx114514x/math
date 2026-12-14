import Suite.PPTV23ReversibleUniformization
import Suite.PPTV23PSDSeries
import Suite.PPTV23MarkovReset
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 1600000
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

theorem no_jump_choi_residual_CP (G : L) (c t : ℝ) (c0 : 0<c) (t0 : 0≤t)
    (p : (J (uniformizedMap G c)).PosSemidef) :
    (J (expGenerator G t)-Real.exp (-(c*t))•J (LinearMap.id:L)).PosSemidef := by
  have h := (hasSum_nat_add_iff' 1).mpr (exponential_uniformized_choi_HasSum G c t c0.ne')
  simp only [Finset.sum_range_one,poissonWeight_zero_count,mapPower0] at h
  exact psd_hasSum_actual _ _ h (fun j =>
    LeanSuite.GlueV10.real_smul_psd _ (poissonWeight_nonneg _ (mul_nonneg c0.le t0) _) (mapPower0_choi_psd _ p (j+1)))

#print axioms no_jump_choi_residual_CP
end
end LeanSuite.PPTSlot
