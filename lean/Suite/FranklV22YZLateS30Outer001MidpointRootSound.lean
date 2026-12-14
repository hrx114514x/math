import Suite.FranklV22YZLateS30Outer001TileParameters

namespace FranklV22YZLateS30Outer001TileParameters
open Real Set FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLateOuterPriceBoxes (sqrtLower sqrtLower_sound)
open FranklV22YZLateFirstOuterConfig (kCode kCode_exact trueK)
open FranklV22YZLateOuterNumerator (realE)
open FranklV22YZEarlyTangent (A0)

/-- The selected rational common root is directed below the original midpoint
expression. The separate guard certifies that the actual two roots are positive. -/
theorem build_root_below_original_midpoint {Q : QInterval} {forced factor fee : ℚ} {r : Row}
    (H : build Q forced factor fee=some r) (F : 0≤factor) :
    (r.tau:ℝ)≤(factor:ℝ)*sqrt (A0 (((((Q.lo+Q.hi)/2:ℚ):ℝ))^2)-trueK) := by
  unfold build at H
  cases A : fastA0Box (point Q.lo) <;> simp [A,Option.bind] at H
  rename_i U
  cases K : evalRowPoint 0 kCode <;> simp [K,Option.bind] at H
  rename_i VK
  cases Z : fastA0Box (point (((Q.lo+Q.hi)/2)^2)) <;> simp [Z,Option.bind] at H
  rename_i VZ
  obtain ⟨_,rfl⟩ := H
  have KK := evalRowPoint_sound 0 kCode K
  have E : realE ((0:ℚ):ℝ) kCode=trueK := kCode_exact
  rw [E] at KK
  have ZZ := fastA0Box_sound (point_ok _ ) Z
  have L : ((VZ.lo-VK.hi:ℚ):ℝ)≤A0 (((((Q.lo+Q.hi)/2:ℚ):ℝ))^2)-trueK := by
    rw [Rat.cast_sub]
    apply sub_le_sub _ KK.2
    simpa only [Rat.cast_pow] using ZZ.1
  have S := (sqrtLower_sound (VZ.lo-VK.hi)).trans (sqrt_le_sqrt L)
  simpa only [Rat.cast_mul] using mul_le_mul_of_nonneg_left S (Rat.cast_nonneg.mpr F)

end FranklV22YZLateS30Outer001TileParameters
#print axioms FranklV22YZLateS30Outer001TileParameters.build_root_below_original_midpoint
