import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
namespace LeanSuite.PPTSlot
open scoped Topology
open Filter
noncomputable section

/-- A genuine local fold of the projection h=v²u(v), using the
nonzero square root of the leading coefficient as the chart slope. -/
theorem seed_complex_local_quadratic_fold_exhaustive
    (u : ℂ→ℂ) (u' r : ℂ) (hu : HasStrictDerivAt u u' 0)
    (hr : r≠0) (sq : r^2=u 0) :
    ∃ v : ℂ→ℂ, ContinuousAt v 0 ∧ v 0=0 ∧
      (∃ ε : ℝ, 0<ε ∧ ContinuousOn v (Metric.ball 0 ε)) ∧
      (∀ᶠ w in 𝓝 (0:ℂ), (v w)^2*u (v w)=w^2) ∧
      (∀ᶠ w in 𝓝 (0:ℂ), w≠0 → v w≠v (-w)) ∧
      (∀ᶠ z in 𝓝 (0:ℂ), ∀ w : ℂ, z^2*u z=w^2 → z=v w ∨ z=v (-w)) := by
  let S (x : ℂ) := x*x
  have hS : HasStrictDerivAt S (2*r) r := by
    convert (hasStrictDerivAt_id r).mul (hasStrictDerivAt_id r) using 1 <;> simp [S,id] <;> ring
  have nS : 2*r≠0 := mul_ne_zero (by norm_num) hr
  let rt := hS.localInverse S (2*r) r nS
  have R0 : S r=u 0 := by simpa [S,pow_two] using sq
  have hR : HasStrictDerivAt rt (2*r)⁻¹ (u 0) := by
    rw [←R0]
    exact hS.to_localInverse nS
  have r0 : rt (u 0)=r := by
    rw [←R0]
    exact (hS.hasStrictFDerivAt_equiv nS).localInverse_apply_image
  have rr : ∀ᶠ z in 𝓝 (0:ℂ), S (rt (u z))=u z := by
    exact hu.continuousAt.eventually ((hS.hasStrictFDerivAt_equiv nS).eventually_right_inverse.filter_mono
      (by rw [R0]))
  let g (x : ℂ) := x*rt (u x)
  have hg : HasStrictDerivAt g r 0 := by
    have H := (hasStrictDerivAt_id (0:ℂ)).mul (hR.comp 0 hu)
    simpa [g,r0,id] using H
  let v := hg.localInverse g r 0 hr
  have gv : ∀ᶠ w in 𝓝 (0:ℂ), g (v w)=w := by
    simpa [g] using (hg.hasStrictFDerivAt_equiv hr).eventually_right_inverse
  have hv : HasStrictDerivAt v r⁻¹ 0 := by simpa [g] using hg.to_localInverse hr
  have v0 : v 0=0 := by
    simpa [g] using (hg.hasStrictFDerivAt_equiv hr).localInverse_apply_image
  have vlim : Tendsto v (𝓝 0) (𝓝 0) := by
    have c : Tendsto v (𝓝 0) (𝓝 (v 0)) := hv.continuousAt
    rwa [v0] at c
  refine ⟨v,hv.continuousAt,v0,?_,?_,?_,?_⟩
  · let H := (hg.hasStrictFDerivAt_equiv hr).toPartialHomeomorph g
    have c : ContinuousOn v H.target := H.continuousOn_symm
    have m : H.target∈𝓝 (0:ℂ) := by
      apply H.open_target.mem_nhds
      simpa [H,g] using (hg.hasStrictFDerivAt_equiv hr).image_mem_toPartialHomeomorph_target
    obtain ⟨ε,ep,e⟩ := Metric.mem_nhds_iff.mp m
    exact ⟨ε,ep,c.mono e⟩
  · filter_upwards [gv,vlim.eventually rr] with w hw hs
    change v w*rt (u (v w))=w at hw
    conv_rhs => rw [←hw]
    rw [mul_pow,show (rt (u (v w)))^2=u (v w) by simpa [S,pow_two] using hs]
  · have nlim : Tendsto (fun w : ℂ=>-w) (𝓝 0) (𝓝 0) := by
      have H : Tendsto (fun w : ℂ=>-w) (𝓝 0) (𝓝 (-0)) := (continuous_id.continuousAt (x:=0)).neg
      simpa only [neg_zero] using H
    filter_upwards [gv,nlim.eventually gv] with w hw hn nz e
    change g (v (-w))= -w at hn
    rw [←e,hw] at hn
    exact nz (by linear_combination hn/2)

  · have vg : ∀ᶠ z : ℂ in 𝓝 0, v (g z)=z :=
      (hg.hasStrictFDerivAt_equiv hr).eventually_left_inverse
    filter_upwards [vg,rr] with z vz rz w e
    have hh : (g z)^2=z^2*u z := by
      change (z*rt (u z))^2=_
      rw [mul_pow,show (rt (u z))^2=u z by simpa [S,pow_two] using rz]
    have h : g z=w ∨ g z= -w := sq_eq_sq_iff_eq_or_eq_neg.mp (hh.trans e)
    exact h.elim (fun zW=>Or.inl (by rw [←zW,vz])) (fun zW=>Or.inr (by rw [←zW,vz]))

#print axioms seed_complex_local_quadratic_fold_exhaustive
end
end LeanSuite.PPTSlot
