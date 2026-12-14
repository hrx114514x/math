import Suite.FranklV22ShiftMinorantD2
import Mathlib.Analysis.Convex.Deriv
namespace FranklV22ShiftInteriorError
open Real Set FranklV22ShiftMinorantD2 FranklV22ShiftKernelTail FranklV22ShiftKernelJensen

/-- Interior entropy interpolation, with the exact coefficient used by
the SHIFT mesh table. We state it for the affine interpolation weights. -/
theorem binEntropy_interior_error {a b u v : ℝ}
    (ha : 0<a) (hab : a<b) (hb : b<1) (hu : 0≤u) (hv : 0≤v) (huv : u+v=1) :
    binEntropy (u*a+v*b) - (u*binEntropy a+v*binEntropy b) ≤
      (b-a)^2/(8*min (a*(1-a)) (b*(1-b))) := by
  let m : ℝ := min (a*(1-a)) (b*(1-b))
  let M : ℝ := 1/m
  have hm : 0<m := lt_min (mul_pos ha (sub_pos.mpr (hab.trans hb)))
    (mul_pos (ha.trans hab) (sub_pos.mpr hb))
  have hM : 0≤M := div_nonneg zero_le_one hm.le
  have bound (z : ℝ) (hz : z∈Icc a b) : m≤z*(1-z) := by
    let p := (b-z)/(b-a)
    let q := (z-a)/(b-a)
    have hba : 0<b-a := sub_pos.mpr hab
    have hp : 0≤p := div_nonneg (sub_nonneg.mpr hz.2) hba.le
    have hq : 0≤q := div_nonneg (sub_nonneg.mpr hz.1) hba.le
    have hpq : p+q=1 := by
      unfold p q
      field_simp [hba.ne']
    have hmean : z=p*a+q*b := by
      unfold p q
      field_simp [hba.ne']
      ring
    have hgeom : z*(1-z) = p*(a*(1-a))+q*(b*(1-b))+p*q*(b-a)^2 := by
      rw [hmean]
      linear_combination -(p*a^2+q*b^2)*hpq
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left (a*(1-a)) (b*(1-b))) hp
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right (a*(1-a)) (b*(1-b))) hq
    have he : p*m+q*m=m := by rw [←add_mul,hpq,one_mul]
    linarith only [hgeom,h₁,h₂,he,mul_nonneg (mul_nonneg hp hq) (sq_nonneg (b-a))]
  let F := fun z : ℝ => binEntropy z+M/2*z^2
  let F' := fun z : ℝ => K' 0 z+M*z
  let F'' := fun z : ℝ => -1/(z*(1-z))+M
  have hF : ConvexOn ℝ (Icc a b) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f':=F') (f'':=F'') (convex_Icc a b) (by
      unfold F
      fun_prop)
    · intro z hz
      rw [interior_Icc] at hz
      have hE := hasDerivAt_binEntropy (ha.trans hz.1).ne' (hz.2.trans hb).ne
      have hP := ((hasDerivAt_id z).pow 2).const_mul (M/2)
      refine HasDerivAt.hasDerivWithinAt ?_
      convert hE.add hP using 1
      unfold F' K'
      simp only [id_eq,sub_zero]
      ring
    · intro z hz
      rw [interior_Icc] at hz
      simpa only [F',F'',id_eq,mul_one] using ((slope_derivative (k:=0) (ha.trans hz.1) (hz.2.trans hb)).add
        ((hasDerivAt_id z).const_mul M)).hasDerivWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have hp := one_div_le_one_div_of_le hm (bound z ⟨hz.1.le,hz.2.le⟩)
      unfold F'' M
      rw [neg_div]
      linarith only [hp]
  have ht := hF.2 (show a∈Icc a b from ⟨le_rfl,hab.le⟩)
      (show b∈Icc a b from ⟨hab.le,le_rfl⟩) hu hv huv
  change F (u*a+v*b) ≤ u*F a+v*F b at ht
  unfold F at ht
  have hsq : (u*a+v*b)^2+u*v*(b-a)^2=u*a^2+v*b^2 := by
    linear_combination (u*a^2+v*b^2)*huv
  have hprod : u*v≤1/4 := by nlinarith [sq_nonneg (u-v), congrArg (fun t : ℝ => t^2) huv]
  have hscaled := mul_le_mul_of_nonneg_right hprod (mul_nonneg (show 0≤M/2 by positivity) (sq_nonneg (b-a)))
  have he : M/2*(b-a)^2/4=(b-a)^2/(8*m) := by unfold M; ring
  change _≤(b-a)^2/(8*m)
  nlinarith only [ht,congrArg (fun t : ℝ => M/2*t) hsq,hscaled,he]

end FranklV22ShiftInteriorError
#print axioms FranklV22ShiftInteriorError.binEntropy_interior_error
