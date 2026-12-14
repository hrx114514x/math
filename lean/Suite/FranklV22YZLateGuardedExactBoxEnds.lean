import Suite.FranklV22YZLateGuardedFirstPairCover
import Suite.FranklV22YZLateActualFittedEndpointDispatch
import Suite.FranklV22YZLateAllowance136OriginalSingletons

namespace FranklV22YZLateGuardedExactBoxEnds
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
open FranklV22YZLateActualFittedEndpointDispatch
open FranklV22YZLateActualPairDerivative (weight)
open FranklV22YZLateGuardedFirstPairCover
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyTangent (A0)

def pairEnds (r : Row) (ql qh : ℚ) (X Y : QInterval) (m : ℚ) (n : ℕ) : Bool :=
  fastBand r (point ql) X Y m n && fastBand r (point qh) X Y m n

theorem actual_box_of_ends {r : Row} {ql qh m : ℚ} {X Y : QInterval} {n : ℕ}
    {x y q w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (ql0 : (ql:ℝ)∈Ioc (0:ℝ) 1) (qh0 : (qh:ℝ)∈Ioc (0:ℝ) 1)
    (HQ : q∈Icc (ql:ℝ) (qh:ℝ)) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (XY : x<y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q)
    (RngL : (X.hi:ℝ)<(ql:ℝ)) (RngH : (qh:ℝ)<(Y.lo:ℝ))
    (h : pairEnds r ql qh X Y m n=true) :
    (m:ℝ)<genuinePaidPair r x y w := by
  obtain ⟨hL,hH⟩ := Bool.and_eq_true_iff.mp h
  have sep := actual_A0_strict_closed X0 Y0 XY
  have endpoint {t : ℚ} (T : (t:ℝ)∈Ioc (0:ℝ) 1) (R : (t:ℝ)∈Icc x y)
      (hc : fastBand r (point t) X Y m n=true) :
      (m:ℝ)<genuinePaidPair r x y (weight (A0 (t:ℝ)) x y) := by
    have D : 0<A0 x-A0 y := sub_pos.mpr sep
    have E : weight (A0 (t:ℝ)) x y∈Icc (0:ℝ) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr (actual_A0_strict_closed.antitoneOn T Y0 R.2)) D.le
      · exact (div_le_one D).2
          (sub_le_sub_right (actual_A0_strict_closed.antitoneOn X0 T R.1) _)
    have F : weight (A0 (t:ℝ)) x y*A0 x+(1-weight (A0 (t:ℝ)) x y)*A0 y=A0 (t:ℝ) := by
      unfold weight
      field_simp [D.ne']
      <;> ring
    simpa only [Rat.cast_ofScientific] using
      fastBand_sound n M A (point_ok t) HX HY X0 Y0 E sep.ne' F hc
  unfold genuinePaidPair
  exact actual_fitted_twoAtoms_from_stripe_edges A X0 Y0 ql0 qh0 XY.le HQ W FIT
    (fun R=>endpoint ql0 R hL) (fun R=>endpoint qh0 R hH) (fun H => False.elim (by linarith only [H.1,HX.2,RngL]))
    (fun H => False.elim (by linarith only [HY.1,H.2,RngH]))

#print axioms actual_box_of_ends
end FranklV22YZLateGuardedExactBoxEnds
