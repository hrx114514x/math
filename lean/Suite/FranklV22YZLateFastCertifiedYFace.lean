import Suite.FranklV22YZLateFastCompactCover

namespace FranklV22YZLateFastCertifiedYFace
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastActualCompactCenterRows
open FranklV22YZLateFastAxisCachedCenterRows
open FranklV22YZLateOriginalPairGradientBox (GradientBox)

theorem comparison_from_increasing_y {r : Row} {B : RowI} {AQ X Y : QInterval}
    {J : GradientBox} {q x y : ℝ} (M : (r.m:ℝ)∈Ioo 0 1)
    (MR : rowIntervals r=some B) (HQ : Holds AQ (FranklV22YZEarlyTangent.A0 q))
    (HX : Holds X x) (HY : Holds Y y) (S : 0≤J.dy.lo)
    (H : rowPairGP r B AQ X Y=some J) :
    score r q x (Y.lo:ℝ)≤score r q x y := by
  have D (t : ℝ) (ht : t∈Icc (Y.lo:ℝ) (Y.hi:ℝ)) :
      ∃ d,Holds J.dy d ∧ HasDerivAt (fun z=>score r q x z) d t :=
    (rowPairGP_sound M MR HQ HX ht H).2.2
  have mono : MonotoneOn (fun z=>score r q x z) (Icc (Y.lo:ℝ) (Y.hi:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      obtain ⟨_,_,hd⟩ := D t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_,_,hd⟩ := D t ⟨ht.1.le,ht.2.le⟩
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d,Jd,hd⟩ := D t ⟨ht.1.le,ht.2.le⟩
      rw [hd.deriv]
      exact (Rat.cast_nonneg.mpr S).trans Jd.1
  exact mono ⟨le_rfl,HY.1.trans HY.2⟩ HY HY.1

theorem comparison_from_decreasing_y {r : Row} {B : RowI} {AQ X Y : QInterval}
    {J : GradientBox} {q x y : ℝ} (M : (r.m:ℝ)∈Ioo 0 1)
    (MR : rowIntervals r=some B) (HQ : Holds AQ (FranklV22YZEarlyTangent.A0 q))
    (HX : Holds X x) (HY : Holds Y y) (S : J.dy.hi≤0)
    (H : rowPairGP r B AQ X Y=some J) :
    score r q x (Y.hi:ℝ)≤score r q x y := by
  have D (t : ℝ) (ht : t∈Icc (Y.lo:ℝ) (Y.hi:ℝ)) :
      ∃ d,Holds J.dy d ∧ HasDerivAt (fun z=>score r q x z) d t :=
    (rowPairGP_sound M MR HQ HX ht H).2.2
  have mono : AntitoneOn (fun z=>score r q x z) (Icc (Y.lo:ℝ) (Y.hi:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro t ht
      obtain ⟨_,_,hd⟩ := D t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_,_,hd⟩ := D t ⟨ht.1.le,ht.2.le⟩
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d,Jd,hd⟩ := D t ⟨ht.1.le,ht.2.le⟩
      rw [hd.deriv]
      exact Jd.2.trans (Rat.cast_nonpos.mpr S)
  exact mono HY ⟨HY.1.trans HY.2,le_rfl⟩ HY.2

def yFaceLower (r : Row) (B : RowI) (AQ X Y : QInterval) (ax ay : AxisBoth) :
    Option ℚ :=
  match cachedRowPairGP B AQ X Y ax.spread ay.spread with
  | none=>none
  | some J=>
    if 0≤J.dy.lo then
      cachedRowPairCenter B AQ X (point Y.lo) ax (mkAxisBoth r B (point Y.lo))
    else if J.dy.hi≤0 then
      cachedRowPairCenter B AQ X (point Y.hi) ax (mkAxisBoth r B (point Y.hi))
    else none

theorem yFaceLower_sound {r : Row} {B : RowI} {AQ X Y : QInterval}
    {v : ℚ} {q x y : ℝ} (M : (r.m:ℝ)∈Ioo 0 1)
    (MR : rowIntervals r=some B) (HQ : Holds AQ (FranklV22YZEarlyTangent.A0 q))
    (HX : Holds X x) (HY : Holds Y y)
    (H : yFaceLower r B AQ X Y (mkAxisBoth r B X) (mkAxisBoth r B Y)=some v) :
    (v:ℝ)≤score r q x y := by
  unfold yFaceLower at H
  change (match cachedRowPairGP B AQ X Y (mkAxis r B X) (mkAxis r B Y) with
    | none=>none
    | some J=> if 0≤J.dy.lo then
        cachedRowPairCenter B AQ X (point Y.lo) (mkAxisBoth r B X) (mkAxisBoth r B (point Y.lo))
      else if J.dy.hi≤0 then
        cachedRowPairCenter B AQ X (point Y.hi) (mkAxisBoth r B X) (mkAxisBoth r B (point Y.hi))
      else none) = some v at H
  rw [cachedRowPairGP_eq] at H
  cases h : rowPairGP r B AQ X Y with
  | none => simp [h] at H
  | some J =>
    simp only [h] at H
    split at H
    · next P =>
      rw [cachedRowPairCenter_eq] at H
      exact (rowPairCenter_sound M MR HQ HX (point_ok Y.lo) H).trans
        (comparison_from_increasing_y M MR HQ HX HY P h)
    · split at H
      · next P =>
        rw [cachedRowPairCenter_eq] at H
        exact (rowPairCenter_sound M MR HQ HX (point_ok Y.hi) H).trans
          (comparison_from_decreasing_y M MR HQ HX HY P h)
      · exact Option.noConfusion H

end FranklV22YZLateFastCertifiedYFace
#print axioms FranklV22YZLateFastCertifiedYFace.yFaceLower_sound

