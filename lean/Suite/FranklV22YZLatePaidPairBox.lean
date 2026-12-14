import Suite.FranklV22YZLateWeightBox
import Suite.FranklV22YZLateOuterPairBoxes

namespace FranklV22YZLatePaidPairBox
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateWeightBox
open FranklV22YZLateOuterPairBoxes

def rationalBend (f g r w : ℚ) : ℚ := w*f+(1-w)*g+w*(1-w)*r

def pairEvalLower (α X Y W : QInterval) (c f g : ℚ) : ℚ :=
  let d := max 0 (Y.lo-X.hi)
  let R := max 0 α.lo*d^2/2
  c+min (rationalBend f g R W.lo) (rationalBend f g R W.hi)

theorem pairEvalLower_sound {AI X Y W : QInterval} {c f g : ℚ}
    {α γ m k τ δ β η extra x y w : ℝ}
    (αI : Holds AI α) (α0 : 0≤α)
    (HX : Holds X x) (HY : Holds Y y) (HW : Holds W w)
    (X1 : x∈Set.Ioc (0:ℝ) 1) (Y1 : y∈Set.Ioc (0:ℝ) 1) (xy : x≤y)
    (wl : 0≤W.lo) (wh : W.hi≤1)
    (F : (f:ℝ)≤atomicSite α γ m k τ δ β η x)
    (G : (g:ℝ)≤atomicSite α γ m k τ δ β η y)
    (C : (c:ℝ)≤γ*(k-τ^2)-extra-η) :
    (pairEvalLower AI X Y W c f g:ℝ)≤twoAtoms α γ m k τ δ β η extra x y w := by
  let d : ℝ := max 0 ((Y.lo:ℝ)-(X.hi:ℝ))
  have D : d≤y-x := max_le (sub_nonneg.mpr xy) (sub_le_sub HY.1 HX.2)
  have W' : w∈Set.Icc (0:ℝ) 1 :=
    ⟨(Rat.cast_nonneg.mpr wl).trans HW.1,HW.2.trans (by exact_mod_cast wh)⟩
  have Z : 0≤d := le_max_left _ _
  have P := pair_box_through_endpoints α0 X1 Y1 W' (show w∈Set.Icc (W.lo:ℝ) (W.hi:ℝ) from HW) Z D F G C
  unfold pairEvalLower rationalBend
  push_cast
  apply le_trans _ P
  have R : max 0 (AI.lo:ℝ)*d^2/2≤α*d^2/2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (max_le α0 αI.1) (sq_nonneg d)) (by norm_num)
  have WL : 0≤(W.lo:ℝ) := Rat.cast_nonneg.mpr wl
  have WH : (W.hi:ℝ)≤1 := by exact_mod_cast wh
  have OO : (W.lo:ℝ)≤(W.hi:ℝ) := HW.1.trans HW.2
  have H0 : 0≤(W.hi:ℝ) := WL.trans OO
  have Lo1 : 0≤1-(W.lo:ℝ) := sub_nonneg.mpr (OO.trans WH)
  have Hi1 : 0≤1-(W.hi:ℝ) := sub_nonneg.mpr WH
  apply add_le_add_left (min_le_min ?_ ?_)
  · unfold bend
    dsimp only [d] at R
    exact add_le_add_left (mul_le_mul_of_nonneg_left R (mul_nonneg WL Lo1)) _
  · unfold bend
    dsimp only [d] at R
    exact add_le_add_left (mul_le_mul_of_nonneg_left R (mul_nonneg H0 Hi1)) _

end FranklV22YZLatePaidPairBox
#print axioms FranklV22YZLatePaidPairBox.pairEvalLower_sound
