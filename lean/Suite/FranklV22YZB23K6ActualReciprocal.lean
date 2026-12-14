import Suite.FranklV22YZB23K6ReciprocalTile
namespace FranklV22YZB23K6ActualReciprocal
open Set FranklV22YZIntervals
open FranklV22YZB23K6Reciprocal (R2)
open FranklV22YZB23K6ReciprocalTile (cover cover_sound)
def Xb : QInterval := ⟨0.617,0.712⟩
def Qb : QInterval := ⟨0.629,0.700⟩
theorem cert : cover 5 Xb Qb=true := by native_decide
theorem actual_K6_reciprocal_curvature {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : |x-q|≤0.012) : (5:ℝ)<R2 q x := by
  obtain ⟨L,U⟩ := abs_le.mp X
  have J : Holds Xb x := by
    constructor
    · change ((0.617:ℚ):ℝ)≤x
      norm_num [Rat.cast_ofScientific]
      linarith only [Q.1,L]
    · change x≤((0.712:ℚ):ℝ)
      norm_num [Rat.cast_ofScientific]
      linarith only [Q.2,U]
  have K : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  exact cover_sound 5 J K cert
end FranklV22YZB23K6ActualReciprocal
#print axioms FranklV22YZB23K6ActualReciprocal.actual_K6_reciprocal_curvature
