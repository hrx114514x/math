import Suite.PPTV23ResetContinuity

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

/-- A positive-time reset term makes the Choi matrix strictly
positive even if the underlying clock distribution is rank deficient. -/
theorem actual_reset_strict_CP_positive_time (F : E) (l g t : ℝ)
    (l0 : 0≤l) (g0 : 0<g) (t0 : 0<t) (fp : (J F).PosSemidef) :
    (J (resetMap F depolarizeMap l g t)).PosDef := by
  rw [resetMap_decomposition]
  let u := Real.exp (-(g*t))
  change (J ((u:ℂ)•poissonMap F (l*t)+((1-u:ℝ):ℂ)•depolarizeMap)).PosDef
  exact positive_choi_noise (poissonMap F (l*t)) (poissonMap_cp F fp _ (mul_nonneg l0 t0.le))
    u (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos g0 t0)))

#print axioms actual_reset_strict_CP_positive_time
end
end LeanSuite.PPTSlot
