import Suite.FranklV22ShiftMinorantD2
import Mathlib.Analysis.Convex.Deriv
namespace FranklV22ShiftEndpointError
open Real Set

theorem negMulLog_half {x : ℝ} (hx : 0≤x) : negMulLog x≤1/2 := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · norm_num
  have hS : 0<sqrt x := sqrt_pos_of_pos hx
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hS)) hx.le
  rw [log_inv,log_sqrt hx.le] at hh
  have he : x*(sqrt x)⁻¹=sqrt x := by
    have hs := sq_sqrt hx.le
    rw [← div_eq_mul_inv]
    apply (div_eq_iff hS.ne').mpr
    rw [pow_two] at hs
    linarith only [hs]
  rw [mul_sub,he,mul_one] at hh
  unfold negMulLog
  nlinarith only [hh,sq_nonneg (sqrt x-1/2),sq_sqrt hx.le]

/-- Endpoint entropy interpolation, with the exact bound used by the
first (and, by binary symmetry, last) cell of the SHIFT mesh. -/
theorem endpoint_error {d u v : ℝ} (hd : 0<d) (hd1 : d<1)
    (hu : 0≤u) (hv : 0≤v) (huv : u+v=1) :
    binEntropy (v*d) - (u*binEntropy 0+v*binEntropy d) ≤
      d/2+d^2/(8*(1-d)) := by
  let M : ℝ := 1/(1-d)
  let F := fun z : ℝ => negMulLog (1-z)+M/2*z^2
  let F' := fun z : ℝ => log (1-z)+1+M*z
  let F'' := fun z : ℝ => -1/(1-z)+M
  have hM : 0≤M := by exact div_nonneg zero_le_one (sub_nonneg.mpr hd1.le)
  have hF : ConvexOn ℝ (Icc 0 d) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f':=F') (f'':=F'') (convex_Icc 0 d) (by
      unfold F
      fun_prop)
    · intro z hz
      rw [interior_Icc] at hz
      have hh : HasDerivAt (fun z : ℝ => 1-z) (-1) z := by
        simpa using (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)
      have hE := (hasDerivAt_negMulLog (sub_pos.mpr (hz.2.trans hd1)).ne').comp
        (h:=fun z : ℝ => 1-z) z hh
      have hP := ((hasDerivAt_id z).pow 2).const_mul (M/2)
      refine HasDerivAt.hasDerivWithinAt ?_
      convert hE.add hP using 1
      unfold F'
      simp only [id_eq,Function.comp_apply]
      ring
    · intro z hz
      rw [interior_Icc] at hz
      have hh : HasDerivAt (fun z : ℝ => 1-z) (-1) z := by
        simpa using (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)
      have hE := (hasDerivAt_log (sub_pos.mpr (hz.2.trans hd1)).ne').comp
        (h:=fun z : ℝ => 1-z) z hh
      have hL := (hE.add_const 1).add ((hasDerivAt_id z).const_mul M)
      refine HasDerivAt.hasDerivWithinAt ?_
      convert hL using 1
      simp [F'',neg_div,div_eq_inv_mul]
    · intro z hz
      rw [interior_Icc] at hz
      have hh := one_div_le_one_div_of_le (sub_pos.mpr hd1) (sub_le_sub_left hz.2.le 1)
      unfold F'' M
      rw [neg_div]
      linarith
  have ht := hF.2 (show (0:ℝ)∈Icc 0 d from ⟨le_rfl,hd.le⟩)
      (show d∈Icc (0:ℝ) d from ⟨hd.le,le_rfl⟩) hu hv huv
  change F (u*0+v*d) ≤ u*F 0+v*F d at ht
  unfold F at ht
  norm_num at ht
  have hsing := mul_le_mul_of_nonneg_left (negMulLog_half hv) hd.le
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,binEntropy_zero,
     binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_mul]
  have hquad : v*d^2-(v*d)^2=u*v*d^2 := by
    linear_combination -(v*d^2)*huv
  have hprod : u*v≤1/4 := by nlinarith [sq_nonneg (u-v), congrArg (fun t : ℝ => t^2) huv]
  have hscaled := mul_le_mul_of_nonneg_right hprod (mul_nonneg (show 0≤M/2 by positivity) (sq_nonneg d))
  have he : M/2*d^2/4=d^2/(8*(1-d)) := by unfold M; field_simp [ne_of_gt (sub_pos.mpr hd1)] <;> ring
  nlinarith only [ht,hsing,congrArg (fun t : ℝ => M/2*t) hquad,hscaled,he]

end FranklV22ShiftEndpointError
#print axioms FranklV22ShiftEndpointError.endpoint_error
