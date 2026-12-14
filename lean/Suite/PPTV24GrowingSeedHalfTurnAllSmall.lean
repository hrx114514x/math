import Suite.PPTV24GrowingSeedQuadraticFoldExhaustive
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
namespace LeanSuite.PPTSlot
open scoped Topology
open Filter
noncomputable section

theorem seed_complex_local_half_turn_exchange_all_small
    (u : ℂ→ℂ) (u' r : ℂ) (hu : HasStrictDerivAt u u' 0)
    (hr : r≠0) (sq : r^2=u 0) (good : ℂ→Prop)
    (good0 : ∀ᶠ v in 𝓝 (0:ℂ),good v) :
    ∃ Z : Set ℂ, Z∈𝓝 0 ∧ ∀ᶠ a : ℝ in 𝓝 0, 0<a → ∃ pathA pathB : ℝ→ℂ,
      Continuous pathA ∧ Continuous pathB ∧
      (∀ t : ℝ, let h := (((a:ℂ)*Complex.exp (((Real.pi*t:ℝ):ℂ)*Complex.I))^2)
        (pathA t)^2*u (pathA t)=h ∧ (pathB t)^2*u (pathB t)=h ∧ pathA t≠pathB t ∧
          good (pathA t) ∧ good (pathB t)) ∧
      pathA 1=pathB 0 ∧ pathB 1=pathA 0 ∧
      (∀ z∈Z,z^2*u z=(a:ℂ)^2 → z=pathA 0 ∨ z=pathB 0) := by
  obtain ⟨v,vc,v0,⟨ε,ep,ec⟩,h,vn,ve⟩ := seed_complex_local_quadratic_fold_exhaustive u u' r hu hr sq
  have vl : Tendsto v (𝓝 0) (𝓝 0) := by
    have H : Tendsto v (𝓝 0) (𝓝 (v 0)) := vc
    rwa [v0] at H
  have vg := vl.eventually good0
  obtain ⟨δ,dp,dd⟩ := Metric.mem_nhds_iff.mp ((h.and vn).and vg)
  let Z : Set ℂ := {z | ∀ w : ℂ, z^2*u z=w^2 → z=v w ∨ z=v (-w)}
  refine ⟨Z,ve,?_⟩
  have small : ∀ᶠ a : ℝ in 𝓝 0, a<ε ∧ a<δ := (show ∀ᶠ a : ℝ in 𝓝 0,a<ε from Iio_mem_nhds ep).and (Iio_mem_nhds dp)
  filter_upwards [small] with a ha ap
  obtain ⟨ae,ad⟩ := ha
  let w (t : ℝ) := (a:ℂ)*Complex.exp (((Real.pi*t:ℝ):ℂ)*Complex.I)
  have wc : Continuous w := by unfold w; fun_prop
  have wn (t : ℝ) : ‖w t‖=a := by
    rw [show w t=(a:ℂ)*Complex.exp (((Real.pi*t:ℝ):ℂ)*Complex.I) from rfl,norm_mul,
      Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap,mul_one]
  have z (t : ℝ) : w t≠0 := by
    intro h0
    have := wn t
    rw [h0,norm_zero] at this
    linarith
  have wb (t : ℝ) : w t∈Metric.ball 0 ε := by
    simpa [Metric.mem_ball,dist_zero_right,wn] using ae
  have wb' (t : ℝ) : -w t∈Metric.ball 0 ε := by
    simpa [Metric.mem_ball,dist_zero_right,wn] using ae
  have pd (t : ℝ) : w t∈Metric.ball 0 δ := by
    simpa [Metric.mem_ball,dist_zero_right,wn] using ad
  have pd' (t : ℝ) : -w t∈Metric.ball 0 δ := by
    simpa [Metric.mem_ball,dist_zero_right,wn] using ad
  have pc : Continuous (fun t=>v (w t)) := continuous_iff_continuousOn_univ.mpr (ec.comp wc.continuousOn (fun x _=>wb x))
  have qc : Continuous (fun t=>v (-w t)) := continuous_iff_continuousOn_univ.mpr (ec.comp wc.neg.continuousOn (fun x _=>wb' x))
  have h01 : w 1= -w 0 := by
    simp [w,Complex.exp_pi_mul_I]
  refine ⟨fun t=>v (w t),fun t=>v (-w t),pc,qc,?_,?_,?_,?_⟩
  · intro t
    change (v (w t))^2*u (v (w t))=(w t)^2 ∧ (v (-w t))^2*u (v (-w t))=(w t)^2 ∧ v (w t)≠v (-w t) ∧ good (v (w t)) ∧ good (v (-w t))
    have hpos := dd (pd t)
    have hneg := dd (pd' t)
    refine ⟨hpos.1.1,?_,hpos.1.2 (z t),hpos.2,hneg.2⟩
    simpa only [neg_pow,Even.neg_pow (by decide : Even 2)] using hneg.1.1
  · change v (w 1)=v (-w 0)
    rw [h01]
  · change v (-w 1)=v (w 0)
    rw [h01,neg_neg]

  · intro z hz e
    have w0 : w 0=(a:ℂ) := by simp [w]
    have hh : z=v (a:ℂ) ∨ z=v (-(a:ℂ)) := hz (a:ℂ) e
    change z=v (w 0) ∨ z=v (-w 0)
    rwa [w0]

#print axioms seed_complex_local_half_turn_exchange_all_small
end
end LeanSuite.PPTSlot
