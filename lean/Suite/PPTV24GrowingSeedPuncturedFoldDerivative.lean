import Suite.PPTV24GrowingSeedActualFold
namespace LeanSuite.PPTSlot
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem seed_quadratic_fold_punctured_derivative (H U : ℂ→ℂ)
    (ua : AnalyticAt ℂ U 0) (un : U 0≠0)
    (hu : H =ᶠ[𝓝 0] fun z=>z^2*U z) :
    ∀ᶠ z : ℂ in 𝓝 0,z≠0 → deriv H z≠0 := by
  have uC : ContDiffAt ℂ 2 U (0:ℂ) := ua.contDiffAt
  have ud : ∀ᶠ v : ℂ in 𝓝 0, HasDerivAt U (deriv U v) v := by
    filter_upwards [ua.eventually_analyticAt] with v a
    exact a.differentiableAt.hasDerivAt
  have dc : ContinuousAt (deriv U) 0 := by
    let F (x : ℂ) := U
    have cf : ContDiffAt ℂ 2 (Function.uncurry F) ((0:ℂ),(0:ℂ)) :=
      uC.comp (0,0) (ContinuousLinearMap.snd ℂ ℂ ℂ).contDiff.contDiffAt
    have idc : ContDiffAt ℂ 1 id (0:ℂ) := contDiff_id.contDiffAt
    have fd : ContDiffAt ℂ 1 (fun x : ℂ => fderiv ℂ U x) 0 := cf.fderiv idc (by norm_num)
    exact (fd.clm_apply (contDiffAt_const (c:=(1:ℂ)))).continuousAt
  let K (z : ℂ) := 2*U z+z*deriv U z
  have kc : ContinuousAt K 0 :=
    (continuousAt_const.mul ua.continuousAt).add (continuous_id.continuousAt.mul dc)
  have k0 : K 0≠0 := by simpa only [K,zero_mul,add_zero] using mul_ne_zero (by norm_num : (2:ℂ)≠0) un
  filter_upwards [ud,hu.deriv,kc.eventually_ne k0] with z dz dz2 nz hz
  have Id : HasDerivAt id (1:ℂ) z := hasDerivAt_id z
  have dU := ((Id.pow 2).mul dz).deriv
  change deriv H z=deriv (fun y : ℂ=>y^2*U y) z at dz2
  rw [dz2,show deriv (fun y : ℂ=>y^2*U y) z=z*K z by
    simpa [K,mul_add,pow_two,mul_comm,mul_left_comm,mul_assoc] using dU]
  exact mul_ne_zero hz nz

#print axioms seed_quadratic_fold_punctured_derivative
end
end LeanSuite.PPTSlot
