import Suite.FranklV22YZLateOuterRowCoefficients
import Suite.FranklV22YZLateExactGramPairDirected
import Suite.FranklV22YZLateFirstOuterCompact
import Suite.FranklV22YZLateOuterMeanTransport
import Suite.FranklV22YZLateFirstOuterFourRateNative

namespace FranklV22YZLateAllowance136ActualCompact
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAtomBox (atomSiteLower atomSiteLower_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFirstOuterConfig (trueK trueDelta trueIndependent αI compareM)
open FranklV22YZLateFirstOuterCompact (gammaI)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateWeightBox (weightBox weightBox_sound)
open FranklV22YZLateExactGramPairDirected

-- Root factors of the manuscript choose a separate tau per fit tile.
-- These exact rational duals are independently valid for the indicated cells.
def profileA : Row := ⟨0.622,0.59112,0.002,0.00136⟩
def profileB : Row := ⟨0.625,0.5488,0.006,0.00136⟩
def stressQA : QInterval := ⟨0.852249,0.85225⟩
def stressXA : QInterval := ⟨0.16760,0.16762⟩
def stressQB : QInterval := ⟨0.859499,0.85950⟩
def stressXB : QInterval := ⟨0.15756,0.15759⟩
def stressY : QInterval := ⟨0.999999,1⟩

def atomRow (r : Row) (B : RowI) (X : QInterval) : Option ℚ :=
  atomSiteLower B.nA gammaI (point r.m) B.nK (point r.tau) B.nD B.nB (point r.eta) X

def pairRowAt (r : Row) (B : RowI) (Q X Y : QInterval) : Option ℚ := do
  let f ← atomRow r B X
  let g ← atomRow r B Y
  return exactGramPairEvalLower B.nA X Y (weightBox Q X Y) B.nBase.lo f g

def pairRow (r : Row) (Q X Y : QInterval) : Option ℚ := do
  let B ← rowIntervals r
  pairRowAt r B Q X Y

def rowCellPositive (r : Row) (Q X Y : QInterval) (margin : ℚ) : Bool :=
  match pairRow r Q X Y with
  | none=>false
  | some L=>decide (margin<L)

theorem paid_actual_from_checked_cell {r : Row} {Q X Y : QInterval} {q x y w : ℝ} {margin : ℚ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A0' : 0 ≤ indepWeight (r.m:ℝ))
    (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) (H : rowCellPositive r Q X Y margin=true) :
    (margin:ℝ)<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
      (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
      (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w := by
  have IG : Holds gammaI sourceΓ := by
    have E : sourceΓ=((0.2224:ℚ):ℝ) := by
      norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]
    rw [E]
    exact point_ok _
  have G0 : 0≤sourceΓ := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  unfold rowCellPositive pairRow at H
  cases B : rowIntervals r with
  | none => simp [B,Option.bind] at H
  | some I =>
    simp only [B,Option.bind_some] at H
    unfold pairRowAt at H
    cases F : atomRow r I X with
    | none => simp [F,Option.bind] at H
    | some f =>
      cases G : atomRow r I Y with
      | none => simp [F,G,Option.bind] at H
      | some g =>
        simp [B,F,G,Option.bind] at H
        have P : margin<exactGramPairEvalLower I.nA X Y (weightBox Q X Y) I.nBase.lo f g :=
          H
        obtain ⟨a,b,k,d,c⟩ := rowIntervals_actual_sound r M B
        have NF := atomSiteLower_sound a IG (point_ok r.m) k (point_ok r.tau)
          d b (point_ok r.eta) HX G0 F
        have NG := atomSiteLower_sound a IG (point_ok r.m) k (point_ok r.tau)
          d b (point_ok r.eta) HY G0 G
        exact (Rat.cast_lt.mpr P).trans_le
          (exactGramPairEvalLower_sound a A0' HX HY (weightBox_sound HQ HX HY W Fit)
            X0 Y0 W NF NG c.1)

theorem native_profileA_hard_endpoint : rowCellPositive profileA stressQA stressXA stressY 0.00019=true :=
  by native_decide
theorem native_profileB_hard_endpoint : rowCellPositive profileB stressQB stressXB stressY 0.00044=true :=
  by native_decide

private theorem actual_indep_nonneg {m : ℝ} (M : m∈Ioo (0:ℝ) 1) (hm : (compareM:ℝ)≤m) :
    0 ≤ indepWeight m := by
  have C := FranklV22YZLateFirstOuterFourRateNative.actual_clock_closed_coefficient_intervals.1
  have L : 0 ≤ trueIndependent := (by norm_num [αI,Rat.cast_ofScientific] :
    0 ≤ (αI.lo:ℝ)).trans C.1
  have M' : (compareM:ℝ)∈Ioo 0 1 := by norm_num [compareM,Rat.cast_ofScientific]
  exact L.trans (FranklV22YZLateOuterMeanTransport.actual_outer_independent_weight_monotone M' M hm)

theorem actual_profileA_hard_endpoint {q x y w : ℝ}
    (HQ : Holds stressQA q) (HX : Holds stressXA x) (HY : Holds stressY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.00019:ℝ)<twoAtoms (indepWeight (profileA.m:ℝ)) sourceΓ (profileA.m:ℝ) trueK
      (profileA.tau:ℝ) trueDelta (beta/(profileA.m:ℝ)) (profileA.eta:ℝ)
      (offset profileA.allowance (profileA.m:ℝ)/(profileA.m:ℝ)^2) x y w := by
  have M : (profileA.m:ℝ)∈Ioo (0:ℝ) 1 := by norm_num [profileA,Rat.cast_ofScientific]
  have A := actual_indep_nonneg M (by norm_num [profileA,compareM,Rat.cast_ofScientific])
  have X0 : x∈Ioc (0:ℝ) 1 := by
    norm_num [Holds,stressXA,Rat.cast_ofScientific] at HX
    exact ⟨by linarith [HX.1],by linarith [HX.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := by
    norm_num [Holds,stressY,Rat.cast_ofScientific] at HY
    exact ⟨by linarith [HY.1],HY.2⟩
  simpa only [Rat.cast_ofScientific] using
    paid_actual_from_checked_cell M A HQ HX HY X0 Y0 W Fit native_profileA_hard_endpoint

theorem actual_profileB_hard_endpoint {q x y w : ℝ}
    (HQ : Holds stressQB q) (HX : Holds stressXB x) (HY : Holds stressY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.00044:ℝ)<twoAtoms (indepWeight (profileB.m:ℝ)) sourceΓ (profileB.m:ℝ) trueK
      (profileB.tau:ℝ) trueDelta (beta/(profileB.m:ℝ)) (profileB.eta:ℝ)
      (offset profileB.allowance (profileB.m:ℝ)/(profileB.m:ℝ)^2) x y w := by
  have M : (profileB.m:ℝ)∈Ioo (0:ℝ) 1 := by norm_num [profileB,Rat.cast_ofScientific]
  have A := actual_indep_nonneg M (by norm_num [profileB,compareM,Rat.cast_ofScientific])
  have X0 : x∈Ioc (0:ℝ) 1 := by
    norm_num [Holds,stressXB,Rat.cast_ofScientific] at HX
    exact ⟨by linarith [HX.1],by linarith [HX.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := by
    norm_num [Holds,stressY,Rat.cast_ofScientific] at HY
    exact ⟨by linarith [HY.1],HY.2⟩
  simpa only [Rat.cast_ofScientific] using
    paid_actual_from_checked_cell M A HQ HX HY X0 Y0 W Fit native_profileB_hard_endpoint

end FranklV22YZLateAllowance136ActualCompact
#print axioms FranklV22YZLateAllowance136ActualCompact.paid_actual_from_checked_cell
#print axioms FranklV22YZLateAllowance136ActualCompact.actual_profileA_hard_endpoint
#print axioms FranklV22YZLateAllowance136ActualCompact.actual_profileB_hard_endpoint
