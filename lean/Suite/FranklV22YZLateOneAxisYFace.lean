import Suite.FranklV22YZLateOneAxisYGradient

namespace FranklV22YZLateOneAxisYFace
open Real Set FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateOneAxisYGradient (rowDy rowDy_sound)
open FranklV22YZLateFastActualCompactCenterRows (score)
open FranklV22YZEarlyTangent (A0)

def oneAxisFace (r : Row) (B : RowI) (AQ X Y : QInterval) : Option ℚ := do
  let J ← rowDy r B AQ X Y
  if 0≤J.2.lo then
    return (← rowDy r B AQ X (point Y.lo)).1.lo
  else if J.2.hi≤0 then
    return (← rowDy r B AQ X (point Y.hi)).1.lo
  else none

theorem comparison_from_increasing_y {r : Row} {B : RowI} {AQ X Y : QInterval}
    {J : QInterval×QInterval} {q x y : ℝ} (M : (r.m:ℝ)∈Ioo 0 1)
    (MR : rowIntervals r=some B) (HQ : Holds AQ (FranklV22YZEarlyTangent.A0 q))
    (HX : Holds X x) (HY : Holds Y y) (S : 0≤J.2.lo)
    (H : rowDy r B AQ X Y=some J) :
    score r q x (Y.lo:ℝ)≤score r q x y := by
  have D (t : ℝ) (ht : t∈Icc (Y.lo:ℝ) (Y.hi:ℝ)) :
      ∃ d,Holds J.2 d ∧ HasDerivAt (fun z=>score r q x z) d t :=
    (rowDy_sound M MR HQ HX ht H).2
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
    {J : QInterval×QInterval} {q x y : ℝ} (M : (r.m:ℝ)∈Ioo 0 1)
    (MR : rowIntervals r=some B) (HQ : Holds AQ (FranklV22YZEarlyTangent.A0 q))
    (HX : Holds X x) (HY : Holds Y y) (S : J.2.hi≤0)
    (H : rowDy r B AQ X Y=some J) :
    score r q x (Y.hi:ℝ)≤score r q x y := by
  have D (t : ℝ) (ht : t∈Icc (Y.lo:ℝ) (Y.hi:ℝ)) :
      ∃ d,Holds J.2 d ∧ HasDerivAt (fun z=>score r q x z) d t :=
    (rowDy_sound M MR HQ HX ht H).2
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

theorem oneAxisFace_sound {r : Row} {B : RowI} {AQ X Y : QInterval}
    {v : ℚ} {q x y : ℝ} (M : (r.m:ℝ)∈Ioo 0 1)
    (MR : rowIntervals r=some B) (HQ : Holds AQ (A0 q))
    (HX : Holds X x) (HY : Holds Y y)
    (H : oneAxisFace r B AQ X Y=some v) :
    (v:ℝ)≤score r q x y := by
  unfold oneAxisFace at H
  cases EJ : rowDy r B AQ X Y with
  | none => simp [EJ] at H
  | some J =>
    simp only [EJ,Bind.bind,Option.bind] at H
    split at H
    · next hsign =>
      cases EL : rowDy r B AQ X (point Y.lo) with
      | none => simp [EL,Bind.bind,Option.bind] at H
      | some vJ =>
        have Ev : vJ.1.lo=v := by simpa [EL,Bind.bind,Option.bind] using H
        rw [←Ev]
        exact (rowDy_sound M MR HQ HX (point_ok Y.lo) EL).1.1.trans
          (comparison_from_increasing_y M MR HQ HX HY hsign EJ)
    · split at H
      · next hsign =>
        cases EU : rowDy r B AQ X (point Y.hi) with
        | none => simp [EU,Bind.bind,Option.bind] at H
        | some vJ =>
          have Ev : vJ.1.lo=v := by simpa [EU,Bind.bind,Option.bind] using H
          rw [←Ev]
          exact (rowDy_sound M MR HQ HX (point_ok Y.hi) EU).1.1.trans
            (comparison_from_decreasing_y M MR HQ HX HY hsign EJ)
      · exact Option.noConfusion H

end FranklV22YZLateOneAxisYFace
#print axioms FranklV22YZLateOneAxisYFace.oneAxisFace_sound

