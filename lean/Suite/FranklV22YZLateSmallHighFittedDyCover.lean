import Suite.FranklV22YZLateSmallHighFittedDy
import Suite.FranklV22YZLateFastCompactCover

namespace FranklV22YZLateSmallHighFittedDyCover
open Set Real FranklV22YZIntervals FranklV22YZLateOuterRowCoefficients
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZLateSmallHighFittedDy (rowCore rowCore_sound)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualPairDerivative (weight)
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
open FranklV22YZLateFastActualCompactCenterRows (score)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZLateActualBivariateRateCenter (actual_two_rate_value_eq)

def cell (r : Row) (B : RowI) (AQ X Y : QInterval) : Bool :=
  match rowCore r B AQ X Y with
  | some J => decide (J.hi ≤ 0)
  | none => false

def cover (r : Row) (B : RowI) (AQ : QInterval) :
    ℕ→QInterval→QInterval→Bool
  | 0,X,Y=> cell r B AQ X Y
  | n+1,X,Y=>cell r B AQ X Y ||
    if Y.hi-Y.lo≤X.hi-X.lo then cover r B AQ n (left X) Y && cover r B AQ n (right X) Y
    else cover r B AQ n X (left Y) && cover r B AQ n X (right Y)

def band (r : Row) (Q X Y : QInterval) (n : ℕ) : Bool :=
  match rowIntervals r,fastA0Box Q with
  | some B,some AQ => cover r B AQ n X Y
  | _,_ => false

theorem cell_sound {r : Row} {B : RowI} {AQ X Y : QInterval} {q x y : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (MR : rowIntervals r=some B)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioo (0:ℝ) 1) (Y0 : y∈Ioo (0:ℝ) 1) (Q0 : q∈Ioc (0:ℝ) 1)
    (xq : x<q) (qy : q≤y)
    (C : cell r B AQ X Y=true) :
    ∃ d,d≤0 ∧ HasDerivAt (score r q x) d y := by
  unfold cell at C
  split at C
  · next J e =>
    obtain ⟨d,D,Hd⟩ := rowCore_sound M MR HQ HX HY X0 Y0 e
    have X1 : x∈Ioc (0:ℝ) 1 := ⟨X0.1,X0.2.le⟩
    have Y1 : y∈Ioc (0:ℝ) 1 := ⟨Y0.1,Y0.2.le⟩
    have S := actual_A0_strict_closed X1 Y1 (xq.trans_le qy)
    have T := actual_A0_strict_closed.antitoneOn X1 Q0 xq.le
    have W : weight (A0 q) x y≤1 :=
      (div_le_one (sub_pos.mpr S)).2 (sub_le_sub_right T (A0 y))
    have P : J.hi≤0 := of_decide_eq_true C
    exact ⟨_,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr W)
      (D.2.trans (Rat.cast_nonpos.mpr P)),Hd⟩
  · contradiction

theorem cover_sound (n : ℕ) {r : Row} {B : RowI} {AQ X Y : QInterval} {q x y : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (MR : rowIntervals r=some B)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioo (0:ℝ) 1) (Y0 : y∈Ioo (0:ℝ) 1) (Q0 : q∈Ioc (0:ℝ) 1)
    (xq : x<q) (qy : q≤y)
    (C : cover r B AQ n X Y=true) :
    ∃ d,d≤0 ∧ HasDerivAt (score r q x) d y := by
  induction n generalizing X Y with
  | zero=> exact cell_sound M MR HQ HX HY X0 Y0 Q0 xq qy C
  | succ n ih=>
    rcases Bool.or_eq_true_iff.mp C with P|R
    · exact cell_sound M MR HQ HX HY X0 Y0 Q0 xq qy P
    · split at R
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
        rcases box_cases HX with K|K
        · exact ih K HY T
        · exact ih K HY U
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
        rcases box_cases HY with K|K
        · exact ih HX K T
        · exact ih HX K U

theorem band_derivative (n : ℕ) {r : Row} {Q X Y : QInterval} {x y q : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioo (0:ℝ) 1) (Y0 : y∈Ioo (0:ℝ) 1) (Q0 : q∈Ioc (0:ℝ) 1)
    (xq : x<q) (qy : q≤y)
    (C : band r Q X Y n=true) :
    ∃ d,d≤0 ∧ HasDerivAt (score r q x) d y := by
  unfold band at C
  split at C
  · next B AQ b a =>
    exact cover_sound n M b (fastA0Box_sound HQ a) HX HY X0 Y0 Q0 xq qy C
  · contradiction

theorem from_upper_face (n : ℕ) {r : Row} {Q X Y : QInterval} {x y q w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioo (0:ℝ) 1) (Q0 : q∈Ioc (0:ℝ) 1) (xq : x<q)
    (Y0 : ∀ t,Holds Y t → t∈Ioo (0:ℝ) 1 ∧ q≤t)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q)
    (C : band r Q X Y n=true)
    (face : 0<score r q x (Y.hi:ℝ)) :
    0<genuinePaidPair r x y w := by
  have diff (t : ℝ) (T : Holds Y t) : ∃ d,d≤0 ∧ HasDerivAt (score r q x) d t :=
    band_derivative n M HQ HX T X0 (Y0 t T).1 Q0 xq (Y0 t T).2 C
  have mono : AntitoneOn (score r q x) (Icc (Y.lo:ℝ) (Y.hi:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro t ht
      obtain ⟨_,_,h⟩ := diff t ht
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_,_,h⟩ := diff t ⟨ht.1.le,ht.2.le⟩
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_,L,h⟩ := diff t ⟨ht.1.le,ht.2.le⟩
      rw [h.deriv]
      exact L
  have xy : x<y := xq.trans_le (Y0 y HY).2
  have sep := (actual_A0_strict_closed ⟨X0.1,X0.2.le⟩
    ⟨(Y0 y HY).1.1,(Y0 y HY).1.2.le⟩ xy).ne'
  unfold genuinePaidPair
  rw [actual_two_rate_value_eq sep FIT]
  exact face.trans_le (mono HY ⟨HY.1.trans HY.2,le_rfl⟩ HY.2)

end FranklV22YZLateSmallHighFittedDyCover
#print axioms FranklV22YZLateSmallHighFittedDyCover.from_upper_face
