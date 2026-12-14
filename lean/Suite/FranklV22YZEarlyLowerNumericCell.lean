import Suite.FranklV22YZEarlyLowerRawBoxes
import Suite.FranklV22YZEarlyLowerPenaltyIntervals
import Suite.FranklV22YZEarlyLowerNumericalFidelity

namespace FranklV22YZEarlyLowerNumericCell
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyRawTransfer
open FranklV22YZEarlyOrientationSourceProof
open FranklV22YZEarlyOrientationNegativeTransfer
open FranklV22YZEarlyOrientationPairMoments (orientationFitPay)
open FranklV22YZEarlyOrientationMomentGuard
open FranklV22YZEarlyOrientationMomentPayment
open FranklV22YZEarlyDirectedFull (qData actual_qData officialData)
open FranklV22YZEarlyLowerPenaltyIntervals
open FranklV22YZEarlyLowerRawBoxes
open FranklV22YZEarlyOrientationTile (recordOutputs)
open FranklV22YZEarlyLowerNumericalFidelity (orientation_checker_semantic_fidelity)
open FranklV10MaskedConstants (bitEntropy)

set_option maxRecDepth 5000

def signTest (Q M F T : QInterval) : Bool :=
  if 0≤T.lo then decide (0<F.lo)
  else match capQ Q M with
  | none => false
  | some C => decide (0<(paidBox F T C).lo)

private theorem positive_low {B : QInterval} {x : ℝ} (H : Holds B x) (h : 0<B.lo) : 0<x := by
  exact (by exact_mod_cast h : (0:ℝ)<(B.lo:ℝ)).trans_le H.1

private theorem nonnegative_low {B : QInterval} {x : ℝ} (H : Holds B x) (h : 0≤B.lo) : 0≤x := by
  exact (by exact_mod_cast h : (0:ℝ)≤(B.lo:ℝ)).trans H.1

theorem signTest_sound {Q M F T : QInterval} {q m f t : ℝ}
    (hQ : Holds Q q) (hM : Holds M m) (hF : Holds F f) (hT : Holds T t)
    (H : signTest Q M F T=true) : 0<f+min 0 t*contrastCap q m := by
  unfold signTest at H
  split at H
  next T0 =>
    rw [min_eq_left (nonnegative_low hT T0),zero_mul,add_zero]
    exact positive_low hF (of_decide_eq_true H)
  next _ =>
    cases E : capQ Q M with
    | none => simp [E] at H
    | some C =>
      rw [E] at H
      exact positive_low (paidBox_sound hF hT (capQ_sound hQ hM E)) (of_decide_eq_true H)

def plainPass (Q M : QInterval) : Bool :=
  match qData Q M with
  | none => false
  | some R => decide (0<R.2.2.2.lo) && signTest Q M R.1 R.2.1

def orientPass (center : QInterval→QInterval→Option QInterval) (Q M : QInterval) : Bool :=
  match rawBoxes Q M with
  | none => false
  | some R =>
    (decide (0<R.2.2.1.lo ∧ 0≤R.2.2.2.1.lo ∧ 0<R.2.2.2.2.lo)) &&
    (signTest Q M R.1 R.2.1 ||
      match center Q M with
      | none => false
      | some C => signTest Q M C R.2.1)

def cellPass (center : QInterval→QInterval→Option QInterval) (Q M : QInterval) : Bool :=
  plainPass Q M || orientPass center Q M

noncomputable def plainPaid (q m : ℝ) := fitted q m+min 0 (transfer q m)*contrastCap q m
noncomputable def orientedPaid (q m : ℝ) :=
  fitted q m+sourceA*orientationFitPay q m (sourceρ m)-c4ori q m sourceA histPrice*(q-m)^2+
    min 0 (transfer q m-sourceMomentCost q 0.48 (m*(q-m))
      (original_low_up q m (m*bitEntropy q/q)) (kOri q m sourceA histPrice)
      (lOri q m sourceA histPrice))*contrastCap q m

def ExactCell (q m : ℝ) : Prop :=
  0<plainPaid q m ∨
   (0<roi q m sourceA histPrice ∧ 0≤kOri q m sourceA histPrice ∧ 0<orientedPaid q m)

private theorem plainPass_sound {Q M : QInterval} {q m : ℝ}
    (HQ : Holds Q q) (HM : Holds M m) (Q1 : q∈Ioo (0.09:ℝ) 1)
    (h : plainPass Q M=true) : 0<plainPaid q m := by
  unfold plainPass at h
  cases R : qData Q M with
  | none => simp [R] at h
  | some r =>
    rcases r with ⟨f,t,e,v⟩
    rw [R] at h
    have J := Bool.and_eq_true_iff.mp h
    have data := actual_qData HQ HM R
    have P := signTest_sound HQ HM data.1 data.2.1 J.2
    have V := positive_low data.2.2.2 (of_decide_eq_true J.1)
    unfold plainPaid
    rwa [FranklV22YZEarlyNumericalFidelity.officialFit_eq_literal q m,
      FranklV22YZEarlyNumericalFidelity.officialTransfer_eq_literal q m Q1 V] at P

private theorem orientationPass_sound
    {center : QInterval→QInterval→Option QInterval}
    (sound : ∀ {Q M C q m}, Holds Q q → Holds M m → center Q M=some C →
      Holds C (recordOutputs q m).1)
    {Q M : QInterval} {q m : ℝ} (HQ : Holds Q q) (HM : Holds M m)
    (M0 : 0.6112≤m) (hmq : m≤q) (Q1 : q∈Ioo (0.09:ℝ) 1)
    (P : orientPass center Q M=true) :
    0<roi q m sourceA histPrice ∧ 0≤kOri q m sourceA histPrice ∧ 0<orientedPaid q m := by
  unfold orientPass at P
  cases R : rawBoxes Q M with
  | none => simp [R] at P
  | some r =>
    rw [R] at P
    have A := Bool.and_eq_true_iff.mp P
    obtain ⟨RR,K,V⟩ := of_decide_eq_true A.1
    have D := rawBoxes_sound HQ HM R
    have C := orientation_checker_semantic_fidelity q m M0 hmq Q1 (positive_low D.2.2.2.2 V)
    have hr := positive_low D.2.2.1 RR
    have hk := nonnegative_low D.2.2.2.1 K
    rw [C.2.2.1] at hr
    rw [C.2.2.2] at hk
    refine ⟨hr,hk,?_⟩
    have S : 0<(recordOutputs q m).1+min 0 (recordOutputs q m).2.1*contrastCap q m := by
      rcases Bool.or_eq_true_iff.mp A.2 with plain | cent
      · exact signTest_sound HQ HM D.1 D.2.1 plain
      · cases H : center Q M with
        | none => simp [H] at cent
        | some i =>
          rw [H] at cent
          exact signTest_sound HQ HM (sound HQ HM H) D.2.1 cent
    unfold orientedPaid
    rwa [C.1,C.2.1] at S

theorem exactCell_of_checked
    {center : QInterval→QInterval→Option QInterval}
    (sound : ∀ {Q M C q m}, Holds Q q → Holds M m → center Q M=some C →
      Holds C (recordOutputs q m).1)
    {Q M : QInterval} {q m : ℝ} (HQ : Holds Q q) (HM : Holds M m)
    (M0 : 0.6112≤m) (hmq : m≤q) (Q1 : q∈Ioo (0.09:ℝ) 1)
    (P : cellPass center Q M=true) :
    ExactCell q m := by
  rcases Bool.or_eq_true_iff.mp P with H|H
  · exact Or.inl (plainPass_sound HQ HM Q1 H)
  · exact Or.inr (orientationPass_sound sound HQ HM M0 hmq Q1 H)

end FranklV22YZEarlyLowerNumericCell
#print axioms FranklV22YZEarlyLowerNumericCell.exactCell_of_checked
