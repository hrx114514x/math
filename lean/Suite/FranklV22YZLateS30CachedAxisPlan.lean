import Suite.FranklV22YZLateS30CancelledPairCover

namespace FranklV22YZLateS30CachedAxisPlan
open Set FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastRawCached (Axis)
open FranklV22YZLateS30CancelledPairCell (pass cache pass_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box)
open FranklV22YZLateS30Outer001TileParameters (admissible admissible_sound)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZEarlyTangent (A0)

inductive AxisTree where
  | leaf (X : QInterval) (a : Axis)
  | fork (X : QInterval) (a : Axis) (l r : AxisTree)

def AxisTree.interval : AxisTree→QInterval
  | .leaf X _ => X
  | .fork X _ _ _ => X

def AxisTree.axis : AxisTree→Axis
  | .leaf _ a => a
  | .fork _ a _ _ => a

def axisTree (r : Row) (B : RowI) : ℕ→QInterval→AxisTree
  | 0,X => .leaf X (cache r B X)
  | n+1,X => .fork X (cache r B X) (axisTree r B n (left X)) (axisTree r B n (right X))

@[simp] theorem root_interval (r : Row) (B : RowI) (n : ℕ) (X : QInterval) :
    (axisTree r B n X).interval=X := by cases n <;> rfl

@[simp] theorem root_axis (r : Row) (B : RowI) (n : ℕ) (X : QInterval) :
    (axisTree r B n X).axis=cache r B X := by cases n <;> rfl

def xSteps : List Bool→ℕ
  | [] => 0
  | false::t => xSteps t
  | true::t => xSteps t+1

def ySteps : List Bool→ℕ
  | [] => 0
  | false::t => ySteps t+1
  | true::t => ySteps t

def balanced : ℕ→ℚ→ℚ→List Bool
  | 0,_,_ => []
  | n+1,a,b =>
    if b≤a then true::balanced n (a/2) b else false::balanced n a (b/2)

/-- A fixed list describes the split directions. The two cached trees
are computed once and shared across all branches. -/
def plannedCover (B : RowI) (AQ : QInterval) (t : ℚ) :
    List Bool→AxisTree→AxisTree→Bool
  | [],X,Y => pass B AQ t X.interval Y.interval X.axis Y.axis
  | true::p,X,Y =>
    pass B AQ t X.interval Y.interval X.axis Y.axis ||
      match X with
      | .leaf .. => false
      | .fork _ _ l r => plannedCover B AQ t p l Y && plannedCover B AQ t p r Y
  | false::p,X,Y =>
    pass B AQ t X.interval Y.interval X.axis Y.axis ||
      match Y with
      | .leaf .. => false
      | .fork _ _ l r => plannedCover B AQ t p X l && plannedCover B AQ t p X r

theorem plannedCover_sound (p : List Bool) {r : Row} {B : RowI} {Q AQ X Y : QInterval}
    {t : ℚ} {q x y w : ℝ} (R : rowIntervals r=some B) (H : admissible r=true)
    (EAQ : fastA0Box Q=some AQ) (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (OK : plannedCover B AQ t p (axisTree r B (xSteps p) X) (axisTree r B (ySteps p) Y)=true) :
    (t:ℝ)<genuinePaidPair r x y w := by
  obtain ⟨M,_,_,_,_,A,_,_,_,_⟩ := admissible_sound H
  have leaf : ∀ {X Y : QInterval}, Holds X x → Holds Y y →
      pass B AQ t X Y (cache r B X) (cache r B Y)=true →
      (t:ℝ)<genuinePaidPair r x y w := by
    intro X Y HX HY P
    exact pass_sound M A R EAQ HQ HX HY X0 Y0 W Fit P
  induction p generalizing X Y with
  | nil =>
    apply leaf HX HY
    simpa only [plannedCover,root_interval,root_axis] using OK
  | cons b p ih =>
    cases b
    · simp only [xSteps,ySteps,plannedCover,root_interval,root_axis,axisTree,Bool.or_eq_true,
        Bool.and_eq_true] at OK
      rcases OK with P|⟨L,R⟩
      · exact leaf HX HY P
      · rcases box_cases HY with HY0|HY1
        · exact ih HX HY0 L
        · exact ih HX HY1 R
    · simp only [xSteps,ySteps,plannedCover,root_interval,root_axis,axisTree,Bool.or_eq_true,
        Bool.and_eq_true] at OK
      rcases OK with P|⟨L,R⟩
      · exact leaf HX HY P
      · rcases box_cases HX with HX0|HX1
        · exact ih HX0 HY L
        · exact ih HX1 HY R

def checkRect (r : Row) (Q X Y : QInterval) (target : ℚ) (depth : ℕ) : Bool :=
  admissible r &&
    match rowIntervals r,fastA0Box Q with
    | some B,some AQ =>
      let p := balanced depth (X.hi-X.lo) (Y.hi-Y.lo)
      plannedCover B AQ target p (axisTree r B (xSteps p) X) (axisTree r B (ySteps p) Y)
    | _,_ => false

theorem checkRect_sound (n : ℕ) {r : Row} {Q X Y : QInterval} {t : ℚ} {q x y w : ℝ}
    (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q)
    (C : checkRect r Q X Y t n=true) :
    (t:ℝ)<genuinePaidPair r x y w := by
  unfold checkRect at C
  obtain ⟨H,C⟩ := Bool.and_eq_true_iff.mp C
  split at C
  · next B AQ R EAQ =>
    exact plannedCover_sound _ R H EAQ HQ HX HY X0 Y0 W FIT C
  · contradiction

end FranklV22YZLateS30CachedAxisPlan
#print axioms FranklV22YZLateS30CachedAxisPlan.checkRect_sound
