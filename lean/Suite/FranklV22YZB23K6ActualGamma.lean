import Suite.FranklV22YZB23K6GammaTile
namespace FranklV22YZB23K6ActualGamma
open Set FranklV22YZIntervals
open FranklV22YZB23K6Moment (gamma2)
open FranklV22YZB23K6GammaTile (cover cover_sound)
def Xb : QInterval := ⟨0.388,0.499⟩
def Qb : QInterval := ⟨0.629,0.700⟩
theorem cert : cover 5 Xb Qb=true := by native_decide
theorem actual_K6_gamma_curvature {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : |x-q|≤0.012) : (20:ℝ)<gamma2 q (q*x) := by
  obtain ⟨L,U⟩ := abs_le.mp X
  have Q0 : 0≤q := by linarith [Q.1]
  have xlo : (0.617:ℝ)≤x := by linarith [Q.1,L]
  have xhi : x≤(0.712:ℝ) := by linarith [Q.2,U]
  have A := mul_le_mul Q.1 xlo (by norm_num : (0:ℝ)≤0.617) Q0
  have B := mul_le_mul Q.2 xhi (by linarith [xlo] : 0≤x) (by norm_num : (0:ℝ)≤0.700)
  have J : Holds Xb (q*x) := by
    constructor
    · change ((0.388:ℚ):ℝ)≤q*x
      norm_num [Rat.cast_ofScientific] at *
      linarith only [A]
    · change q*x≤((0.499:ℚ):ℝ)
      norm_num [Rat.cast_ofScientific] at *
      linarith only [B]
  have K : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  exact cover_sound 5 J K cert
end FranklV22YZB23K6ActualGamma
#print axioms FranklV22YZB23K6ActualGamma.actual_K6_gamma_curvature
