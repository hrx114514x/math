import Suite.FranklV22YZLateHighEdgeLogParam

namespace FranklV22YZLateHighEdgeLogSeams
open Real Set
open FranklV22YZIntervals FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateHighEdgeLogParam
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZLateActualHighEdgeMonotone (leadCoeff boundedRest)
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZEarlyTangent (A0)

def boxCover (r : Row) (B : RowI) (AQ : QInterval) (L : ℚ) :
    ℕ→QInterval→QInterval→Bool
  | 0,X,Y=>logCheck r B AQ X Y L
  | n+1,X,Y=>logCheck r B AQ X Y L ||
    if X.hi-X.lo≥(4:ℚ)*(Y.hi-Y.lo) then
      boxCover r B AQ L n (left X) Y && boxCover r B AQ L n (right X) Y
    else boxCover r B AQ L n X (left Y) && boxCover r B AQ L n X (right Y)

theorem boxCover_sound (n : ℕ) {r : Row} {B : RowI} {AQ X Y : QInterval}
    {α β k δ q x y e : ℝ} {L : ℚ}
    (L0 : 0≤L) (logBound : log (1-e)≤-(L:ℝ))
    (a : Holds B.nA α) (b : Holds B.nB β) (kI : Holds B.nK k)
    (α0 : 0≤α) (η0 : 0≤(r.eta:ℝ)) (τ0 : 0<(r.tau:ℝ))
    (xQ : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (qQ : q∈Ioc (0:ℝ) 1)
    (xy1 : x≤q) (xy2 : q≤y) (x1 : x<1)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (H : boxCover r B AQ L n X Y=true) :
    let m : ℝ := (r.m:ℝ)
    let τ : ℝ := (r.tau:ℝ)
    let η : ℝ := (r.eta:ℝ)
    let Fx := atomicSite α 0.2224 m k τ δ β η x
    0<A0 x-A0 y ∧ A0 (y*y)≤k ∧
      0≤leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y ∧
      leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y*log (1-e)+
        boundedRest α 0.2224 m k τ β η x (A0 q) y≤0 := by
  induction n generalizing X Y with
  | zero=> exact logCheck_sound L0 logBound a b kI α0 η0 τ0 xQ Y0 qQ xy1 xy2 x1 HQ HX HY H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with T|U
    · exact logCheck_sound L0 logBound a b kI α0 η0 τ0 xQ Y0 qQ xy1 xy2 x1 HQ HX HY T
    · split at U
      · obtain ⟨P,Q⟩ := Bool.and_eq_true_iff.mp U
        rcases box_cases HX with A|A
        · exact ih A HY P
        · exact ih A HY Q
      · obtain ⟨P,Q⟩ := Bool.and_eq_true_iff.mp U
        rcases box_cases HY with A|A
        · exact ih HX A P
        · exact ih HX A Q
end FranklV22YZLateHighEdgeLogSeams
#print axioms FranklV22YZLateHighEdgeLogSeams.boxCover_sound
