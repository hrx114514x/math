import Suite.FranklV22YZLateAllowance136ActualCompact
import Suite.FranklV22YZLateAllowance136TailCoverage
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateAllowance136OriginalSingletons
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAtomBox (atomSiteLower_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (atomicSite twoAtoms atom_expansion_exact bend)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateFirstOuterCompact (gammaI)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZEarlyDirectedFull (left right box_cases)

def qBandA : QInterval := ⟨0.85,0.85225⟩
def qBandB : QInterval := ⟨0.856,0.8595⟩

def singletonCell (r : Row) (B : RowI) (X : QInterval) (target : ℚ) : Bool :=
  match atomRow r B X with
  | none=>false
  | some f=>decide (target<B.nBase.lo+f)

def singletonCover (r : Row) (B : RowI) (target : ℚ) : ℕ→QInterval→Bool
  | 0,X=>singletonCell r B X target
  | n+1,X=>singletonCell r B X target ||
      (singletonCover r B target n (left X) && singletonCover r B target n (right X))

def singletonBand (r : Row) (target : ℚ) (n : ℕ) (X : QInterval) : Bool :=
  match rowIntervals r with
  | none=>false
  | some B=>singletonCover r B target n X

noncomputable def genuineSingleton (r : Row) (x w : ℝ) : ℝ :=
  twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
    (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
    (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x x w

theorem singletonCell_sound {r : Row} {B : RowI} {X : QInterval} {target : ℚ} {x w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (I : rowIntervals r=some B) (HX : Holds X x)
    (H : singletonCell r B X target=true) :
    (target:ℝ)<genuineSingleton r x w := by
  unfold singletonCell at H
  split at H
  · contradiction
  · next f ef =>
    have L : target<B.nBase.lo+f := of_decide_eq_true H
    have L' : (target:ℝ)<((B.nBase.lo+f:ℚ):ℝ) := Rat.cast_lt.mpr L
    push_cast at L'
    obtain ⟨a,b,k,d,base⟩ := rowIntervals_actual_sound r M I
    have G : Holds gammaI sourceΓ := by
      have E : sourceΓ=((0.2224:ℚ):ℝ) := by
        norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]
      rw [E]
      exact point_ok _
    have G0 : 0≤sourceΓ := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
    have S := atomSiteLower_sound a G (point_ok r.m) k (point_ok r.tau) d b (point_ok r.eta) HX G0 ef
    unfold genuineSingleton
    rw [atom_expansion_exact]
    have J (f a : ℝ) : bend f f (a*(2*f-f-f)) w=f := by unfold bend; ring
    have E : (2*FranklV22YZEarlyTangent.A0 (x*x)-FranklV22YZEarlyTangent.A0 (x*x)-
      FranklV22YZEarlyTangent.A0 (x*x))=0 := by ring
    rw [E,mul_zero]
    have K (f : ℝ) : bend f f 0 w=f := by unfold bend; ring
    rw [K]
    exact L'.trans_le (add_le_add base.1 S)

theorem singletonCover_sound (n : ℕ) {r : Row} {B : RowI} {X : QInterval} {target : ℚ} {x w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (I : rowIntervals r=some B) (HX : Holds X x)
    (H : singletonCover r B target n X=true) :
    (target:ℝ)<genuineSingleton r x w := by
  induction n generalizing X with
  | zero=>exact singletonCell_sound M I HX H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact singletonCell_sound M I HX L
    · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
      rcases box_cases HX with P|P
      · exact ih P T
      · exact ih P U

theorem singletonBand_sound (n : ℕ) {r : Row} {X : QInterval} {target : ℚ} {x w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (HX : Holds X x) (H : singletonBand r target n X=true) :
    (target:ℝ)<genuineSingleton r x w := by
  unfold singletonBand at H
  split at H
  · contradiction
  · next B eq=>exact singletonCover_sound n M eq HX H

theorem original_136_bandA_all_singletons_numeric : singletonBand profileA 0.005 9 qBandA=true :=
  by native_decide
theorem original_136_bandB_all_singletons_numeric : singletonBand profileB 0.008 9 qBandB=true :=
  by native_decide

theorem original_136_bandA_all_fitted_singletons {q w : ℝ} (Q : Holds qBandA q) :
    (0.005:ℝ)<genuineSingleton profileA q w := by
  simpa only [Rat.cast_ofScientific] using singletonBand_sound 9
    (by norm_num [profileA,Rat.cast_ofScientific] : (profileA.m:ℝ)∈Ioo 0 1)
    Q (w:=w) original_136_bandA_all_singletons_numeric

theorem original_136_bandB_all_fitted_singletons {q w : ℝ} (Q : Holds qBandB q) :
    (0.008:ℝ)<genuineSingleton profileB q w := by
  simpa only [Rat.cast_ofScientific] using singletonBand_sound 9
    (by norm_num [profileB,Rat.cast_ofScientific] : (profileB.m:ℝ)∈Ioo 0 1)
    Q (w:=w) original_136_bandB_all_singletons_numeric

end FranklV22YZLateAllowance136OriginalSingletons
#print axioms FranklV22YZLateAllowance136OriginalSingletons.original_136_bandA_all_fitted_singletons
#print axioms FranklV22YZLateAllowance136OriginalSingletons.original_136_bandB_all_fitted_singletons
