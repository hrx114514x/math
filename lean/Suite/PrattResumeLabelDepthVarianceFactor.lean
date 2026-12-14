import Suite.PrattResumeLabelDepthNearAll
namespace Pratt
noncomputable section
set_option maxHeartbeats 1000000

theorem pratt_label_depth_variance_factor (z : ℂ) (u : ℝ) (hu : 0<u) :
    (u:ℂ)^(z+star z-1)/(u:ℂ)=
      ((‖prattLabelDepthFactor (z-1) u‖^2:ℝ):ℂ) := by
  have he : z+star z-1-1=((2*z.re-2:ℝ):ℂ) := by
    rw [Complex.star_def]
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
    <;> ring
  rw [←pratt_label_depth_factor_eq_cpow (z+star z-1) hu,pratt_label_depth_factor_divide _ u hu,
    he,pratt_label_depth_factor_eq_cpow _ hu,←Complex.ofReal_cpow hu.le,
    pratt_label_depth_factor_norm (z-1) u hu,Complex.sub_re,Complex.one_re,
    ←Real.rpow_mul_natCast hu.le]
  congr 2
  push_cast
  ring

theorem pratt_label_depth_variance_factor_phase (z : ℂ) (u : ℝ) (hu : 0<u) :
    ‖prattLabelDepthFactor (z-1) u‖=Real.exp (-(Real.log u)*(1-z.re)) := by
  rw [pratt_label_depth_factor_norm (z-1) u hu,Complex.sub_re,Complex.one_re,
    Real.rpow_def_of_pos hu]
  congr 1
  ring

#print axioms pratt_label_depth_variance_factor
#print axioms pratt_label_depth_variance_factor_phase
end
end Pratt
