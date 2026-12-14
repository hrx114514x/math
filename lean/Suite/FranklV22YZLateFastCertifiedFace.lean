import Suite.FranklV22YZLateFastCompactCover

namespace FranklV22YZLateFastCertifiedFace
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastActualCompactCenterRows
open FranklV22YZLateFastAxisCachedCenterRows
open FranklV22YZLateOriginalPairGradientBox (GradientBox)

theorem comparison_from_increasing_x {r : Row} {B : RowI} {AQ X Y : QInterval}
    {J : GradientBox} {q x y : ℝ} (M : (r.m:ℝ)∈Ioo 0 1)
    (MR : rowIntervals r=some B) (HQ : Holds AQ (FranklV22YZEarlyTangent.A0 q))
    (HX : Holds X x) (HY : Holds Y y) (S : 0≤J.dx.lo)
    (H : rowPairGP r B AQ X Y=some J) :
    score r q (X.lo:ℝ) y≤score r q x y := by
  have D (t : ℝ) (ht : t∈Icc (X.lo:ℝ) (X.hi:ℝ)) :
      ∃ d,Holds J.dx d ∧ HasDerivAt (fun z=>score r q z y) d t :=
    (rowPairGP_sound M MR HQ ht HY H).2.1
  have mono : MonotoneOn (fun z=>score r q z y) (Icc (X.lo:ℝ) (X.hi:ℝ)) := by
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
  exact mono ⟨le_rfl,HX.1.trans HX.2⟩ HX HX.1

theorem comparison_from_decreasing_x {r : Row} {B : RowI} {AQ X Y : QInterval}
    {J : GradientBox} {q x y : ℝ} (M : (r.m:ℝ)∈Ioo 0 1)
    (MR : rowIntervals r=some B) (HQ : Holds AQ (FranklV22YZEarlyTangent.A0 q))
    (HX : Holds X x) (HY : Holds Y y) (S : J.dx.hi≤0)
    (H : rowPairGP r B AQ X Y=some J) :
    score r q (X.hi:ℝ) y≤score r q x y := by
  have D (t : ℝ) (ht : t∈Icc (X.lo:ℝ) (X.hi:ℝ)) :
      ∃ d,Holds J.dx d ∧ HasDerivAt (fun z=>score r q z y) d t :=
    (rowPairGP_sound M MR HQ ht HY H).2.1
  have mono : AntitoneOn (fun z=>score r q z y) (Icc (X.lo:ℝ) (X.hi:ℝ)) := by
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
  exact mono HX ⟨HX.1.trans HX.2,le_rfl⟩ HX.2

def xFaceLower (r : Row) (B : RowI) (AQ X Y : QInterval) (ax ay : AxisBoth) :
    Option ℚ :=
  match cachedRowPairGP B AQ X Y ax.spread ay.spread with
  | none=>none
  | some J=>
    if 0≤J.dx.lo then
      cachedRowPairCenter B AQ (point X.lo) Y (mkAxisBoth r B (point X.lo)) ay
    else if J.dx.hi≤0 then
      cachedRowPairCenter B AQ (point X.hi) Y (mkAxisBoth r B (point X.hi)) ay
    else none

theorem xFaceLower_sound {r : Row} {B : RowI} {AQ X Y : QInterval}
    {v : ℚ} {q x y : ℝ} (M : (r.m:ℝ)∈Ioo 0 1)
    (MR : rowIntervals r=some B) (HQ : Holds AQ (FranklV22YZEarlyTangent.A0 q))
    (HX : Holds X x) (HY : Holds Y y)
    (H : xFaceLower r B AQ X Y (mkAxisBoth r B X) (mkAxisBoth r B Y)=some v) :
    (v:ℝ)≤score r q x y := by
  unfold xFaceLower at H
  change (match cachedRowPairGP B AQ X Y (mkAxis r B X) (mkAxis r B Y) with
    | none=>none
    | some J=> if 0≤J.dx.lo then
        cachedRowPairCenter B AQ (point X.lo) Y (mkAxisBoth r B (point X.lo)) (mkAxisBoth r B Y)
      else if J.dx.hi≤0 then
        cachedRowPairCenter B AQ (point X.hi) Y (mkAxisBoth r B (point X.hi)) (mkAxisBoth r B Y)
      else none) = some v at H
  rw [cachedRowPairGP_eq] at H
  cases h : rowPairGP r B AQ X Y with
  | none => simp [h] at H
  | some J =>
    simp only [h] at H
    split at H
    · next P =>
      rw [cachedRowPairCenter_eq] at H
      exact (rowPairCenter_sound M MR HQ (point_ok X.lo) HY H).trans
        (comparison_from_increasing_x M MR HQ HX HY P h)
    · split at H
      · next P =>
        rw [cachedRowPairCenter_eq] at H
        exact (rowPairCenter_sound M MR HQ (point_ok X.hi) HY H).trans
          (comparison_from_decreasing_x M MR HQ HX HY P h)
      · exact Option.noConfusion H

end FranklV22YZLateFastCertifiedFace
#print axioms FranklV22YZLateFastCertifiedFace.xFaceLower_sound
