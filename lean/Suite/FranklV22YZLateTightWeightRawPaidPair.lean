import Suite.FranklV22YZLateFastRawPaidPair
import Suite.FranklV22YZLateFittedWeightTightBox

namespace FranklV22YZLateTightWeightRawPaidPair
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateFastRawAtom (atomSiteLower atomSiteLower_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFirstOuterConfig (trueK trueDelta trueIndependent αI compareM)
open FranklV22YZLateFirstOuterCompact (gammaI)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateFittedWeightTightBox (weightFrom actual_weight_box_sound)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box)
open FranklV22YZLateFastRawGram

def atomRow (r : Row) (B : RowI) (X : QInterval) : Option ℚ :=
  atomSiteLower B.nA gammaI (point r.m) B.nK (point r.tau) B.nD B.nB (point r.eta) X

def pairRowAt (r : Row) (B : RowI) (Q X Y : QInterval) : Option ℚ := do
  let f ← atomRow r B X
  let g ← atomRow r B Y
  return exactGramPairEvalLower B.nA X Y (weightFrom (fastA0Box Q) (fastA0Box X) (fastA0Box Y)) B.nBase.lo f g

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
        have P : margin<exactGramPairEvalLower I.nA X Y (weightFrom (fastA0Box Q) (fastA0Box X) (fastA0Box Y)) I.nBase.lo f g :=
          H
        obtain ⟨a,b,k,d,c⟩ := rowIntervals_actual_sound r M B
        have NF := atomSiteLower_sound a IG (point_ok r.m) k (point_ok r.tau)
          d b (point_ok r.eta) HX G0 F
        have NG := atomSiteLower_sound a IG (point_ok r.m) k (point_ok r.tau)
          d b (point_ok r.eta) HY G0 G
        exact (Rat.cast_lt.mpr P).trans_le
          (exactGramPairEvalLower_sound a A0' HX HY (actual_weight_box_sound HQ HX HY W Fit)
            X0 Y0 W NF NG c.1)


end FranklV22YZLateTightWeightRawPaidPair
#print axioms FranklV22YZLateTightWeightRawPaidPair.paid_actual_from_checked_cell
