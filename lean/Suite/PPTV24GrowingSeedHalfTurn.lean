import Suite.PPTV24GrowingSeedQuadraticFold
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
namespace LeanSuite.PPTSlot
open scoped Topology
open Filter
noncomputable section

theorem seed_complex_local_half_turn_exchange
    (u : ℂ→ℂ) (u' r : ℂ) (hu : HasStrictDerivAt u u' 0)
    (hr : r≠0) (sq : r^2=u 0) :
    ∃ a : ℝ, 0<a ∧ ∃ pathA pathB : ℝ→ℂ,
      Continuous pathA ∧ Continuous pathB ∧
      (∀ t : ℝ, let h := (((a:ℂ)*Complex.exp (((Real.pi*t:ℝ):ℂ)*Complex.I))^2)
        (pathA t)^2*u (pathA t)=h ∧ (pathB t)^2*u (pathB t)=h ∧ pathA t≠pathB t) ∧
      pathA 1=pathB 0 ∧ pathB 1=pathA 0 := by
  obtain ⟨v,_,_,⟨ε,ep,ec⟩,h,vn⟩ := seed_complex_local_quadratic_fold u u' r hu hr sq
  obtain ⟨δ,dp,dd⟩ := Metric.mem_nhds_iff.mp (h.and vn)
  let a : ℝ := min ε δ/2
  have ap : 0<a := half_pos (lt_min ep dp)
  have ae : a<ε := (half_lt_self (lt_min ep dp)).trans_le (min_le_left _ _)
  have ad : a<δ := (half_lt_self (lt_min ep dp)).trans_le (min_le_right _ _)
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
  refine ⟨a,ap,fun t=>v (w t),fun t=>v (-w t),pc,qc,?_,?_,?_⟩
  · intro t
    change (v (w t))^2*u (v (w t))=(w t)^2 ∧ (v (-w t))^2*u (v (-w t))=(w t)^2 ∧ v (w t)≠v (-w t)
    have hpos := dd (pd t)
    have hneg := dd (pd' t)
    refine ⟨hpos.1,?_,hpos.2 (z t)⟩
    simpa only [neg_pow,Even.neg_pow (by decide : Even 2)] using hneg.1
  · change v (w 1)=v (-w 0)
    rw [h01]
  · change v (-w 1)=v (w 0)
    rw [h01,neg_neg]

#print axioms seed_complex_local_half_turn_exchange
end
end LeanSuite.PPTSlot
