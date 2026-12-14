import Suite.FranklV22YZLateCachedRawEndpoints
import Suite.FranklV22YZLateAllowance136OriginalSingletons

namespace FranklV22YZLateCachedRawClippedEndpoints
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastCachedRawHybrid (band band_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateAllowance136OriginalSingletons (genuineSingleton)
open FranklV22YZLateActualFittedEndpointDispatch
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
open FranklV22YZLateActualPairDerivative (weight)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyTangent (A0)

def clippedEnds (r : Row) (ql qh : ℚ) (X Yl Yh : QInterval) (m : ℚ) (n : ℕ) : Bool :=
  band r (point ql) X Yl m n && band r (point qh) X Yh m n

theorem clipped_endpoints_pair_sound {r : Row} {ql qh m : ℚ} {X Yl Yh : QInterval} {n : ℕ}
    {x y q w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (ql0 : (ql:ℝ)∈Ioc (0:ℝ) 1) (qh0 : (qh:ℝ)∈Ioc (0:ℝ) 1)
    (HQ : q∈Icc (ql:ℝ) (qh:ℝ)) (HX : Holds X x) (HY : Holds Yl y)
    (HY' : (qh:ℝ)≤y → Holds Yh y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (before : x<(ql:ℝ)) (after : (ql:ℝ)≤y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q)
    (single : y∈Icc (ql:ℝ) (qh:ℝ) → (m:ℝ)<genuineSingleton r y w)
    (h : clippedEnds r ql qh X Yl Yh m n=true) :
    (m:ℝ)<genuinePaidPair r x y w := by
  obtain ⟨hL,hH⟩ := Bool.and_eq_true_iff.mp h
  have XY : x<y := before.trans_le after
  have sep := actual_A0_strict_closed X0 Y0 XY
  have endpoint {t : ℚ} {Y : QInterval} (T : (t:ℝ)∈Ioc (0:ℝ) 1)
      (R : (t:ℝ)∈Icc x y) (Yy : Holds Y y)
      (hc : band r (point t) X Y m n=true) :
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
    exact band_sound n M A (point_ok t) HX Yy X0 Y0 E sep.ne' F hc
  unfold genuinePaidPair
  exact actual_fitted_twoAtoms_from_stripe_edges A X0 Y0 ql0 qh0 XY.le HQ W FIT
    (fun R=>endpoint ql0 R HY hL) (fun R=>endpoint qh0 R (HY' R.2) hH)
    (fun R=>False.elim (not_le_of_gt before R.1)) single

#print axioms clipped_endpoints_pair_sound
end FranklV22YZLateCachedRawClippedEndpoints
