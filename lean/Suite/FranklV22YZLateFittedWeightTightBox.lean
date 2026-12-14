import Suite.FranklV22YZLateFastDirectedCoordinate

namespace FranklV22YZLateFittedWeightTightBox
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZEarlyTangent (A0)

def hull (AQ AX AY : QInterval) : QInterval :=
  ⟨if 0<AX.hi-AY.hi then max 0 ((AQ.lo-AY.hi)/(AX.hi-AY.hi)) else 0,
   if 0<AX.lo-AY.lo then min 1 ((AQ.hi-AY.lo)/(AX.lo-AY.lo)) else 1⟩

theorem hull_sound {AQ AX AY : QInterval} {q x y w : ℝ}
    (HQ : Holds AQ q) (HX : Holds AX x) (HY : Holds AY y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*x+(1-w)*y=q) :
    Holds (hull AQ AX AY) w := by
  have h0 : 0≤1-w := sub_nonneg.mpr W.2
  have B1 : (AQ.lo:ℝ)≤w*(AX.hi:ℝ)+(1-w)*(AY.hi:ℝ) := by
    apply HQ.1.trans
    rw [←FIT]
    exact add_le_add (mul_le_mul_of_nonneg_left HX.2 W.1) (mul_le_mul_of_nonneg_left HY.2 h0)
  have B2 : w*(AX.lo:ℝ)+(1-w)*(AY.lo:ℝ)≤(AQ.hi:ℝ) := by
    apply le_trans _ HQ.2
    rw [←FIT]
    exact add_le_add (mul_le_mul_of_nonneg_left HX.1 W.1) (mul_le_mul_of_nonneg_left HY.1 h0)
  constructor
  · change ((if 0<AX.hi-AY.hi then max 0 ((AQ.lo-AY.hi)/(AX.hi-AY.hi)) else 0 : ℚ):ℝ)≤w
    split
    · next D =>
      push_cast
      apply max_le W.1
      have d : 0<(AX.hi:ℝ)-(AY.hi:ℝ) := by exact_mod_cast D
      apply (div_le_iff₀ d).2
      nlinarith only [B1]
    · simpa only [Rat.cast_zero] using W.1
  · change w≤((if 0<AX.lo-AY.lo then min 1 ((AQ.hi-AY.lo)/(AX.lo-AY.lo)) else 1 : ℚ):ℝ)
    split
    · next D =>
      push_cast
      apply le_min W.2
      have d : 0<(AX.lo:ℝ)-(AY.lo:ℝ) := by exact_mod_cast D
      apply (le_div_iff₀ d).2
      nlinarith only [B2]
    · simpa only [Rat.cast_one] using W.2

def weightFrom (aq ax ay : Option QInterval) : QInterval :=
  match aq,ax,ay with
  | some q,some x,some y=>hull q x y
  | _,_,_=>⟨0,1⟩

theorem actual_weight_box_sound {Q X Y : QInterval} {q x y w : ℝ}
    (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    Holds (weightFrom (fastA0Box Q) (fastA0Box X) (fastA0Box Y)) w := by
  unfold weightFrom
  split
  · next q x y eq ex ey =>
    exact hull_sound (fastA0Box_sound HQ eq) (fastA0Box_sound HX ex) (fastA0Box_sound HY ey) W FIT
  · simpa only [Holds,Rat.cast_zero,Rat.cast_one] using W

end FranklV22YZLateFittedWeightTightBox
#print axioms FranklV22YZLateFittedWeightTightBox.actual_weight_box_sound
