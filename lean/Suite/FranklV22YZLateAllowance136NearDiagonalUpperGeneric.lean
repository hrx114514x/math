import Suite.FranklV22YZLateAllowance136NearDiagonal
import Suite.FranklV22YZLateAllowance136ActualMiddleCoverCore

namespace FranklV22YZLateAllowance136NearDiagonalUpper
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136ActualMiddleCompact
open FranklV22YZLateAllowance136OriginalSingletons
open FranklV22YZLateAllowance136NearDiagonal
open FranklV22YZLateActualFitWindowEndpoint
open FranklV22YZLateActualCompactCenterRows (score)
open FranklV22YZLateActualBivariateRateCenter (F actual_two_rate_value_eq)
open FranklV22YZLateActualPairDerivative (weight)
open FranklV22YZLateAtomBox (A0Box A0Box_sound)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterFittedScore (indepWeight)

def endpointCover (r : Row) (q : ℚ) (fuel : ℕ) (X Y : QInterval) : Bool :=
  match rowIntervals r, A0Box (point q) with
  | some B,some AQ=>compactCover r B (point q) AQ 0 fuel X Y
  | _,_=>false

theorem fitted_between {x y q : ℝ} (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1)
    (XY : x<y) (Q : q∈Icc x y) :
    let w := weight (A0 q) x y
    w∈Icc (0:ℝ) 1 ∧ w*A0 x+(1-w)*A0 y=A0 q := by
  have hq : q∈Ioc (0:ℝ) 1 := ⟨X.1.trans_le Q.1,Q.2.trans Y.2⟩
  have hxy := sub_pos.mpr (actual_A0_strict_closed X Y XY)
  have hQlo := actual_A0_strict_closed.antitoneOn hq Y Q.2
  have hQhi := actual_A0_strict_closed.antitoneOn X hq Q.1
  unfold weight
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hQlo) hxy.le,(div_le_one hxy).mpr (by linarith only [hQhi])⟩,?_⟩
  field_simp [hxy.ne'] <;> ring

theorem endpointCover_score_sound (n : ℕ) {r : Row} {t : ℚ} {X Y : QInterval} {x y : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (HX : Holds X x) (HY : Holds Y y) (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (XY : x<y) (Q : (t:ℝ)∈Icc x y)
    (H : endpointCover r t n X Y=true) : 0<score r (t:ℝ) x y := by
  have D : A0 x≠A0 y := ne_of_gt (actual_A0_strict_closed X0 Y0 XY)
  obtain ⟨hW,hFit⟩ := fitted_between X0 Y0 XY Q
  unfold endpointCover at H
  split at H
  · next B AQ eb ea =>
    have J := compactCover_sound n M A eb (point_ok t) (A0Box_sound (point_ok t) ea)
      HX HY X0 Y0 hW D hFit H
    unfold genuinePaidPair at J
    rw [actual_two_rate_value_eq D hFit] at J
    simpa only [score,Rat.cast_zero] using J
  · contradiction

theorem upper_of_q_endpoints (n : ℕ) {r : Row} {ql qh : ℚ} {X Y : QInterval} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (HX : Holds X x) (HY : Holds Y y) (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (XY : x<y) (Ql : (ql:ℝ)∈Icc x y) (Qh : (qh:ℝ)∈Icc x y)
    (Q : q∈Icc (ql:ℝ) (qh:ℝ))
    (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (Hl : endpointCover r ql n X Y=true) (Hh : endpointCover r qh n X Y=true) :
    0<originalNearPair r x y w := by
  have I (z : ℝ) (Hz : z∈Icc x y) : z∈Ioc (0:ℝ) 1 :=
    ⟨X0.1.trans_le Hz.1,Hz.2.trans Y0.2⟩
  have H' := fitted_stripe_endpoint_floor A X0 Y0 XY (I _ Ql) (I _ Qh) Q
    (endpointCover_score_sound n M A HX HY X0 Y0 XY Ql Hl)
    (endpointCover_score_sound n M A HX HY X0 Y0 XY Qh Hh)
  unfold originalNearPair
  rw [actual_two_rate_value_eq (ne_of_gt (actual_A0_strict_closed X0 Y0 XY)) Fit]
  exact H'

end FranklV22YZLateAllowance136NearDiagonalUpper
