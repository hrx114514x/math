import Suite.FranklV22YZLateOuterNumerator
import Suite.FranklV22YZEarlyActualJetSourceBridge
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateOuterNumerator
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds moving_seed)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)

def roof : ℚ := 0.91324
def roofExpr := db (hb (c roof)) (c roof)

def numeratorBox (allowance : ℚ) (M : QInterval) : Option (QInterval×QInterval) := do
  let J := liftSeeds M 1
  let V ← jetE J (offsetE allowance .mean)
  let B ← jetE J β
  let E ← jetE J roofExpr
  return (B.val,sub (add (rmul (rmul B.val M) E.val) (rmul (point 2) V.val)) (rmul M V.der))

theorem numeratorBox_sound {allowance : ℚ} {M B N : QInterval} {m : ℝ} (HM : Holds M m)
    (H : numeratorBox allowance M=some (B,N)) :
    Holds B beta ∧ ∃ d, HasDerivAt (offset allowance) d m ∧
      Holds N (beta*m*A0 (roof:ℝ)+2*offset allowance m-m*d) := by
  unfold numeratorBox at H
  let J := liftSeeds M 1
  cases HV : jetE J (offsetE allowance .mean) with
  | none => simp [J,HV] at H
  | some V =>
    cases HB : jetE J β with
    | none => simp [J,HV,HB] at H
    | some F =>
      cases HE : jetE J roofExpr with
      | none => simp [J,HV,HB,HE] at H
      | some E =>
        have Eq : (F.val,sub (add (rmul (rmul F.val M) E.val) (rmul (point 2) V.val)) (rmul M V.der))=(B,N) := by
          simpa [J,HV,HB,HE] using H
        obtain ⟨BV,⟨D,BD,HD⟩⟩ := jetE_sound (moving_seed HM) _ HV
        have Bβ : Holds F.val beta := (jetE_sound (moving_seed HM) _ HB).1
        have AA : Holds E.val (A0 (roof:ℝ)) := by
          have U := (jetE_sound (moving_seed HM) _ HE).1
          change Holds E.val (FranklV22ShiftEntropyConcave.h (roof:ℝ)/(roof:ℝ)) at U
          unfold A0
          rwa [FranklV22ShiftLateScalar.h_eq_bin,←bitEntropy_eq_bin] at U
        have EqF := congrArg Prod.fst Eq
        change F.val=B at EqF
        have EqS := congrArg Prod.snd Eq
        change (sub (add (rmul (rmul F.val M) E.val) (rmul (point 2) V.val)) (rmul M V.der))=N at EqS
        refine ⟨EqF ▸ Bβ,D,HD,?_⟩
        rw [←EqS]
        exact sub_ok (add_ok (rmul_ok (rmul_ok Bβ HM) AA) (rmul_ok (point_ok 2) BV)) (rmul_ok HM BD)

def checkNumerator (allowance margin : ℚ) (M : QInterval) : Bool :=
  match numeratorBox allowance M with
  | none => false
  | some (B,N) => decide (0≤B.lo ∧ margin<N.lo)

theorem A0_antitone_actual : AntitoneOn A0 (Set.Ioo (0:ℝ) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact fun x h => (A0_derivative x h).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (A0_derivative x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(A0_derivative x hx).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])).le (sq_nonneg x)

theorem checkNumerator_sound {allowance margin : ℚ} {M : QInterval} {q m : ℝ}
    (H : checkNumerator allowance margin M=true) (HM : Holds M m)
    (mq : 0<m) (Q : q∈Set.Ioo (0:ℝ) 1) (qr : q≤(roof:ℝ)) :
    ∃ d, HasDerivAt (normalizedTail allowance q) (d/m^3) m ∧ (margin:ℝ)<d := by
  unfold checkNumerator at H
  cases E : numeratorBox allowance M with
  | none => simp [E] at H
  | some B =>
    rcases B with ⟨B,N⟩
    rw [E] at H
    obtain ⟨PB,PN⟩ := of_decide_eq_true H
    obtain ⟨hB,d,hD,hN⟩ := numeratorBox_sound HM E
    have bp : 0≤beta := (Rat.cast_nonneg.mpr PB).trans hB.1
    have qroof : (roof:ℝ)∈Set.Ioo (0:ℝ) 1 := by norm_num [roof,Rat.cast_ofScientific]
    have Y := A0_antitone_actual Q qroof qr
    have K := mul_le_mul_of_nonneg_left Y (mul_nonneg bp mq.le)
    refine ⟨_,normalized_tail_derivative allowance q mq hD,?_⟩
    have PN' := (Rat.cast_lt.mpr PN).trans_le hN.1
    linarith only [PN',K]

def coverNumerator (allowance margin : ℚ) : ℕ→QInterval→Bool
  | 0,M => checkNumerator allowance margin M
  | n+1,M => checkNumerator allowance margin M ||
      (coverNumerator allowance margin n (left M) && coverNumerator allowance margin n (right M))

theorem coverNumerator_sound {allowance margin : ℚ} (fuel : ℕ) {M : QInterval} {q m : ℝ}
    (H : coverNumerator allowance margin fuel M=true) (HM : Holds M m) (mq : 0<m)
    (Q : q∈Set.Ioo (0:ℝ) 1) (qr : q≤(roof:ℝ)) :
    ∃ d, HasDerivAt (normalizedTail allowance q) (d/m^3) m ∧ (margin:ℝ)<d := by
  induction fuel generalizing M with
  | zero => exact checkNumerator_sound H HM mq Q qr
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with Main | Branch
    · exact checkNumerator_sound Main HM mq Q qr
    · have H' := Bool.and_eq_true_iff.mp Branch
      rcases box_cases HM with L|R
      · exact ih H'.1 L
      · exact ih H'.2 R

end FranklV22YZLateOuterNumerator
#print axioms FranklV22YZLateOuterNumerator.coverNumerator_sound
