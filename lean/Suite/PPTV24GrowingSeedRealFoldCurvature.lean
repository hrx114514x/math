import Suite.PPTV24GrowingSeedActualFold
namespace LeanSuite.PPTSlot
open scoped Topology
open Filter
noncomputable section
set_option maxHeartbeats 800000
theorem seed_second_partial_contDiff (H : ℝ × ℝ → ℝ)
    (hc : ContDiffAt ℝ 2 H (0:ℝ × ℝ)) :
    ContinuousAt (fun x : ℝ × ℝ => deriv (deriv (fun v => H (x.1,v))) x.2) 0 := by
  let op (K : ℝ × ℝ → ℝ) (x : ℝ × ℝ) := deriv (fun v => K (x.1,v)) x.2
  have gen (K : ℝ × ℝ → ℝ) (m n : WithTop ℕ∞)
      (hc : ContDiffAt ℝ n K (0:ℝ × ℝ)) (hmn : m+1≤n) :
      ContDiffAt ℝ m (op K) (0:ℝ × ℝ) := by
    let cf (x : ℝ × ℝ) (v : ℝ) := K (x.1,v)
    let j (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (p.1.1,p.2)
    have jd : ContDiff ℝ n j := by unfold j; fun_prop
    have fcd : ContDiffAt ℝ n (Function.uncurry cf) ((0:ℝ × ℝ),(0:ℝ)) :=
      hc.comp (0,0) jd.contDiffAt
    have sd : ContDiffAt ℝ m (fun x : ℝ × ℝ => x.2) (0:ℝ × ℝ) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt
    exact (fcd.fderiv sd hmn).clm_apply contDiffAt_const
  have h1 := gen H 1 2 hc (by norm_num)
  have h0 := gen (op H) 0 1 h1 (by norm_num)
  exact h0.continuousAt

theorem seed_fold_second_derivative (H U : ℝ→ℝ) (hu : ContDiffAt ℝ 2 U 0)
    (e : H =ᶠ[𝓝 0] fun v => v^2*U v) :
    deriv (deriv H) 0=2*U 0 := by
  let K (v : ℝ) := v^2*U v
  have d : ∀ᶠ v : ℝ in 𝓝 0, HasDerivAt U (deriv U v) v := by
    filter_upwards [hu.eventually (by decide)] with v h
    exact (h.differentiableAt (by norm_num)).hasDerivAt
  have ud : DifferentiableAt ℝ U 0 := hu.differentiableAt (by norm_num)
  have u'd : DifferentiableAt ℝ (deriv U) 0 := by
    let F (x : ℝ) := U
    have cf : ContDiffAt ℝ 2 (Function.uncurry F) ((0:ℝ),(0:ℝ)) :=
      hu.comp (0,0) (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt
    have idc : ContDiffAt ℝ 1 id (0:ℝ) := contDiff_id.contDiffAt
    have fd : ContDiffAt ℝ 1 (fun x : ℝ => fderiv ℝ U x) 0 := cf.fderiv idc (by norm_num)
    exact (fd.clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt (by norm_num)
  have Gr : deriv K =ᶠ[𝓝 0] fun v => 2*v*U v+v^2*deriv U v := by
    filter_upwards [d] with v hv
    have idv : HasDerivAt id (1:ℝ) v := hasDerivAt_id v
    simpa [K] using ((idv.pow 2).mul hv).deriv
  have id0 : HasDerivAt id (1:ℝ) 0 := hasDerivAt_id 0
  have dd : HasDerivAt (fun v : ℝ => 2*v*U v+v^2*deriv U v) (2*U 0) 0 := by
    simpa using (((id0.const_mul 2).mul ud.hasDerivAt).add ((id0.pow 2).mul u'd.hasDerivAt))
  exact (dd.congr_of_eventuallyEq (e.deriv.trans Gr)).deriv
#print axioms seed_second_partial_contDiff
#print axioms seed_fold_second_derivative
end
end LeanSuite.PPTSlot
