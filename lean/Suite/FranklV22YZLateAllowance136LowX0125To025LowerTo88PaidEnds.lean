import Suite.FranklV22YZLateTightWeightCachedHybrid
import Suite.FranklV22YZLateActualFittedEndpointDispatch
import Suite.FranklV22YZLateAllowance136OriginalSingletons

namespace FranklV22YZLateAllowance136LowX0125To025LowerTo88PaidEnds
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
open FranklV22YZLateActualFittedEndpointDispatch
open FranklV22YZLateActualPairDerivative (weight)
open FranklV22YZLateTightWeightCachedHybrid (band band_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyTangent (A0)

def lowerX : QInterval := ⟨0.0125,0.025⟩
def lowerY (q : ℚ) : QInterval := ⟨q,0.88⟩
def ends (r : Row) (ql qh : ℚ) (n : ℕ) : Bool :=
  band r (point ql) lowerX (lowerY ql) 0.0005 n &&
  band r (point qh) lowerX (lowerY qh) 0.0005 n

theorem lower_fast_paid_of_ends {r : Row} {ql qh : ℚ} {x y q w : ℝ} {n : ℕ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (ql0 : (ql:ℝ)∈Ioc (0:ℝ) 1) (qh0 : (qh:ℝ)∈Ioc (0:ℝ) 1)
    (SX : (0.025:ℝ)<(ql:ℝ))
    (HQ : q∈Icc (ql:ℝ) (qh:ℝ)) (HX : Holds lowerX x) (HY : Holds (lowerY ql) y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q)
    (single : ∀ t∈Icc (ql:ℝ) (qh:ℝ), (0.0005:ℝ)<genuineSingleton r t w)
    (h : ends r ql qh n=true) :
    (0.0005:ℝ)<genuinePaidPair r x y w := by
  obtain ⟨hL,hH⟩ := Bool.and_eq_true_iff.mp h
  have XX := HX
  norm_num [Holds,lowerX,Rat.cast_ofScientific] at XX
  have YY : (ql:ℝ)≤y ∧ y≤(0.88:ℝ) := by
    simpa only [Holds,lowerY,Rat.cast_ofScientific] using HY
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [XX.1],by linarith [XX.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨ql0.1.trans_le YY.1,by linarith [YY.2]⟩
  have XY : x<y := by linarith only [XX.2,SX,YY.1]
  have sep := actual_A0_strict_closed X0 Y0 XY
  have endpoint {t : ℚ} (T : (t:ℝ)∈Ioc (0:ℝ) 1) (R : (t:ℝ)∈Icc x y)
      (hc : band r (point t) lowerX (lowerY t) 0.0005 n=true) :
      (0.0005:ℝ)<genuinePaidPair r x y (weight (A0 (t:ℝ)) x y) := by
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
    have Yt : Holds (lowerY t) y := by
      simpa only [Holds,lowerY,Rat.cast_ofScientific] using And.intro R.2 YY.2
    simpa only [Rat.cast_ofScientific] using
      band_sound n M A (point_ok t) HX Yt X0 Y0 E sep.ne' F hc
  unfold genuinePaidPair
  exact actual_fitted_twoAtoms_from_stripe_edges A X0 Y0 ql0 qh0 XY.le HQ W FIT
    (fun R=>endpoint ql0 R hL) (fun R=>endpoint qh0 R hH) (single x) (single y)

private theorem configA : coarseRowCheck profileA=true := by native_decide
private theorem configB : coarseRowCheck profileB=true := by native_decide

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
theorem lower_A_ends_numeric : ends profileA 0.85 0.85225 12=true := by native_decide
#print axioms lower_A_ends_numeric

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
theorem lower_B_ends_numeric : ends profileB 0.856 0.8595 12=true := by native_decide
#print axioms lower_B_ends_numeric

theorem actual_profileA_lower_paired_fast {x y q w : ℝ}
    (HQ : Holds qBandA q) (HX : Holds lowerX x) (HY : Holds (lowerY 0.85) y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileA x y w := by
  have M : (profileA.m:ℝ)∈Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configA).1
  exact lower_fast_paid_of_ends (ql:=0.85) (qh:=0.85225) M A
    (by norm_num [Rat.cast_ofScientific]) (by norm_num [Rat.cast_ofScientific])
    (by norm_num [Rat.cast_ofScientific]) HQ HX HY W FIT
    (fun t ht => (by norm_num : (0.0005:ℝ)<0.005).trans
      (original_136_bandA_all_fitted_singletons (q:=t) (w:=w) ht)) lower_A_ends_numeric

theorem actual_profileB_lower_paired_fast {x y q w : ℝ}
    (HQ : Holds qBandB q) (HX : Holds lowerX x) (HY : Holds (lowerY 0.856) y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileB x y w := by
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configB).1
  exact lower_fast_paid_of_ends (ql:=0.856) (qh:=0.8595) M A
    (by norm_num [Rat.cast_ofScientific]) (by norm_num [Rat.cast_ofScientific])
    (by norm_num [Rat.cast_ofScientific]) HQ HX HY W FIT
    (fun t ht => (by norm_num : (0.0005:ℝ)<0.008).trans
      (original_136_bandB_all_fitted_singletons (q:=t) (w:=w) ht)) lower_B_ends_numeric

#print axioms lower_fast_paid_of_ends
#print axioms actual_profileA_lower_paired_fast
#print axioms actual_profileB_lower_paired_fast
end FranklV22YZLateAllowance136LowX0125To025LowerTo88PaidEnds


