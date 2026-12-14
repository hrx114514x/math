import Suite.FranklV22YZExteriorPrices

namespace FranklV22YZExteriorPrices
open Set

/-- Appendix B.3 Step 2: three-factor overflow at the common cap. -/
theorem actual_B3_three_factor_overflow (a b c C : ℝ)
    (A : a∈Icc (0:ℝ) 1) (B : b∈Icc (0:ℝ) 1)
    (D : c∈Icc (0:ℝ) 1) (H : C∈Icc (0:ℝ) 1) :
    max 0 (a*b*c-C^3) ≤ (C+(1-C)^2/3)*
      (max 0 (a-C)+max 0 (b-C)+max 0 (c-C)) := by
  let x := max 0 (a-C)
  let y := max 0 (b-C)
  let z := max 0 (c-C)
  let d := 1-C
  have C0 := H.1
  have x0 : 0≤x := le_max_left _ _
  have y0 : 0≤y := le_max_left _ _
  have z0 : 0≤z := le_max_left _ _
  have d0 : 0≤d := sub_nonneg.mpr H.2
  have xd : x≤d := max_le d0 (sub_le_sub_right A.2 C)
  have yd : y≤d := max_le d0 (sub_le_sub_right B.2 C)
  have zd : z≤d := max_le d0 (sub_le_sub_right D.2 C)
  have tx : a≤C+x := by linarith only [le_max_right (0:ℝ) (a-C)]
  have ty : b≤C+y := by linarith only [le_max_right (0:ℝ) (b-C)]
  have tz : c≤C+z := by linarith only [le_max_right (0:ℝ) (c-C)]
  have P : a*b*c≤(C+x)*(C+y)*(C+z) :=
    mul_le_mul (mul_le_mul tx ty B.1 (add_nonneg C0 x0)) tz D.1
      (mul_nonneg (add_nonneg C0 x0) (add_nonneg C0 y0))
  have pair (u v : ℝ) (u0 : 0≤u) (v0 : 0≤v) (ud : u≤d) (vd : v≤d) :
      2*u*v≤d*(u+v) := by
    have X := mul_le_mul_of_nonneg_left vd u0
    have Y := mul_le_mul_of_nonneg_right ud v0
    nlinarith only [X,Y]
  have S : x*y+x*z+y*z≤d*(x+y+z) := by
    nlinarith only [pair x y x0 y0 xd yd,pair x z x0 z0 xd zd,pair y z y0 z0 yd zd]
  have xy : x*y≤d^2 := by
    simpa [pow_two] using mul_le_mul xd yd y0 d0
  have xz : x*z≤d^2 := by
    simpa [pow_two] using mul_le_mul xd zd z0 d0
  have yz : y*z≤d^2 := by
    simpa [pow_two] using mul_le_mul yd zd z0 d0
  have T : x*y*z≤d^2/3*(x+y+z) := by
    have X : x*y*z ≤ d^2*x := by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right yz x0
    have Y : x*y*z ≤ d^2*y := by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right xz y0
    have Z : x*y*z ≤ d^2*z := mul_le_mul_of_nonneg_right xy z0
    calc
      x*y*z = (x*y*z+x*y*z+x*y*z)/3 := by ring
      _ ≤ (d^2*x+d^2*y+d^2*z)/3 :=
        div_le_div_of_nonneg_right (add_le_add (add_le_add X Y) Z) (by norm_num)
      _ = _ := by ring
  have E : C^2+C*d=C := by dsimp [d]; ring
  change max 0 (a*b*c-C^3)≤(C+d^2/3)*(x+y+z)
  apply max_le
  · positivity
  · calc
      a*b*c-C^3 ≤ (C+x)*(C+y)*(C+z)-C^3 := sub_le_sub_right P _
      _ = C^2*(x+y+z)+C*(x*y+x*z+y*z)+x*y*z := by ring
      _ ≤ C^2*(x+y+z)+C*(d*(x+y+z))+(d^2/3*(x+y+z)) :=
        add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left S C0) _) T
      _ = (C^2+C*d+d^2/3)*(x+y+z) := by ring
      _ = _ := by rw [E]

end FranklV22YZExteriorPrices
#print axioms FranklV22YZExteriorPrices.actual_B3_three_factor_overflow

