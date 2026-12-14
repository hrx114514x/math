import Suite.FranklV22YZLateAllowance136OriginalSingletons
import Suite.FranklV22YZLateActualFitWindowEndpoint

namespace FranklV22YZLateAllowance136NearDiagonal
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterPairBoxes (twoAtoms atom_expansion_exact bend)
open FranklV22YZLatePairTailSeries (S29_mixed_kernel_gap)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta compareM αI trueIndependent)
open FranklV22YZLateOuterNumerator (beta offset)
set_option linter.unusedSectionVars false

noncomputable def originalNearPair (r : Row) (x y w : ℝ) : ℝ :=
  twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
    (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
    (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w

theorem original_near_pair_of_singletons {r : Row} {x y w L : ℝ}
    (A : 0 ≤ indepWeight (r.m:ℝ)) (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1)
    (hx : L<genuineSingleton r x w) (hy : L<genuineSingleton r y w) :
    L<originalNearPair r x y w := by
  have hGap : 0≤2*A0 (x*y)-A0 (x*x)-A0 (y*y) :=
    (by positivity : 0≤(x-y)^2/2).trans (S29_mixed_kernel_gap X Y)
  have hG : 0≤w*(1-w)*indepWeight (r.m:ℝ)*(2*A0 (x*y)-A0 (x*x)-A0 (y*y)) :=
    mul_nonneg (mul_nonneg (mul_nonneg W.1 (sub_nonneg.mpr W.2)) A) hGap
  have hExact : originalNearPair r x y w =
      w*genuineSingleton r x w+(1-w)*genuineSingleton r y w+
        w*(1-w)*indepWeight (r.m:ℝ)*(2*A0 (x*y)-A0 (x*x)-A0 (y*y)) := by
    simp only [originalNearPair,genuineSingleton,atom_expansion_exact,bend]
    ring
  rw [hExact]
  have hBlend : L<w*genuineSingleton r x w+(1-w)*genuineSingleton r y w := by
    rcases eq_or_lt_of_le W.1 with h|h
    · subst w
      simpa using hy
    · have A := mul_lt_mul_of_pos_left hx h
      have B := mul_le_mul_of_nonneg_left hy.le (sub_nonneg.mpr W.2)
      linarith only [A,B]
  exact hBlend.trans_le (le_add_of_nonneg_right hG)

private theorem near_indep_nonneg {r : Row} (M : (r.m:ℝ)∈Ioo (0:ℝ) 1)
    (hm : (compareM:ℝ)≤r.m) : 0 ≤ indepWeight (r.m:ℝ) := by
  have C := FranklV22YZLateFirstOuterFourRateNative.actual_clock_closed_coefficient_intervals.1
  have L : 0 ≤ trueIndependent := (by norm_num [αI,Rat.cast_ofScientific] :
    0 ≤ (αI.lo:ℝ)).trans C.1
  have M' : (compareM:ℝ)∈Ioo 0 1 := by norm_num [compareM,Rat.cast_ofScientific]
  exact L.trans (FranklV22YZLateOuterMeanTransport.actual_outer_independent_weight_monotone M' M hm)

theorem original_near_pair_checked {r : Row} {X Y : QInterval} {x y w : ℝ} (n : ℕ)
    (M : (r.m:ℝ)∈Ioo (0:ℝ) 1) (A : (compareM:ℝ)≤r.m)
    (HX : Holds X x) (HY : Holds Y y) (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1)
    (hBX : singletonBand r 0 n X=true) (hBY : singletonBand r 0 n Y=true) :
    0<originalNearPair r x y w := by
  have hX : 0<genuineSingleton r x w := by
    simpa using singletonBand_sound n M HX (w:=w) hBX
  have hY : 0<genuineSingleton r y w := by
    simpa using singletonBand_sound n M HY (w:=w) hBY
  exact original_near_pair_of_singletons (near_indep_nonneg M A) X0 Y0 W hX hY

def nearX : QInterval := ⟨0.82,0.85⟩
def nearYA : QInterval := ⟨0.85,0.875⟩
def nearYB : QInterval := ⟨0.856,0.885⟩

private theorem positive_unit_of_holds {X : QInterval} {x : ℝ} (H : Holds X x)
    (H0 : 0<X.lo) (H1 : X.hi≤1) : x∈Ioc (0:ℝ) 1 :=
  ⟨(Rat.cast_pos.mpr H0).trans_le H.1,H.2.trans (by exact_mod_cast H1)⟩

set_option maxRecDepth 7000 in
theorem nearA_x_numeric : singletonBand profileA 0 8 nearX=true := by native_decide

set_option maxRecDepth 7000 in
theorem nearA_y_numeric : singletonBand profileA 0 8 nearYA=true := by native_decide

theorem original_136_A_near_diagonal_any_weight {x y w : ℝ}
    (X : Holds nearX x) (Y : Holds nearYA y) (W : w∈Icc (0:ℝ) 1) :
    0<originalNearPair profileA x y w := by
  exact original_near_pair_checked 8
    (by norm_num [profileA,Rat.cast_ofScientific])
    (by norm_num [profileA,compareM,Rat.cast_ofScientific])
    X Y (positive_unit_of_holds X (by norm_num [nearX]) (by norm_num [nearX]))
    (positive_unit_of_holds Y (by norm_num [nearYA]) (by norm_num [nearYA]))
    W nearA_x_numeric nearA_y_numeric

#print axioms original_136_A_near_diagonal_any_weight

set_option maxRecDepth 7000 in
theorem nearB_x_numeric : singletonBand profileB 0 8 nearX=true := by native_decide

set_option maxRecDepth 7000 in
theorem nearB_y_numeric : singletonBand profileB 0 8 nearYB=true := by native_decide

theorem original_136_B_near_diagonal_any_weight {x y w : ℝ}
    (X : Holds nearX x) (Y : Holds nearYB y) (W : w∈Icc (0:ℝ) 1) :
    0<originalNearPair profileB x y w := by
  exact original_near_pair_checked 8
    (by norm_num [profileB,Rat.cast_ofScientific])
    (by norm_num [profileB,compareM,Rat.cast_ofScientific])
    X Y (positive_unit_of_holds X (by norm_num [nearX]) (by norm_num [nearX]))
    (positive_unit_of_holds Y (by norm_num [nearYB]) (by norm_num [nearYB]))
    W nearB_x_numeric nearB_y_numeric

#print axioms original_136_B_near_diagonal_any_weight

end FranklV22YZLateAllowance136NearDiagonal
