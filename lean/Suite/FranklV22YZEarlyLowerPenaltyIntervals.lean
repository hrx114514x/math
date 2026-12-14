import Suite.FranklV22YZEarlyOrientationNegativeTransfer
import Suite.FranklV22YZEarlyOrientationTile

namespace FranklV22YZEarlyLowerPenaltyIntervals
open Real Set
open FranklV22YZIntervals
open FranklV22ShiftEntropyConcave (h)
open FranklV22YZEarlyOrientationNegativeTransfer (contrastCap)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyOrientationTile
open FranklV10MaskedConstants (bitEntropy)

def penaltyInstructions : List Instr := [
  .q, .m, .const 0, .const 1,
  .apply .mul 3 2,  -- p=q*m
  .apply .mul 4 4,  -- b=q*q
  .apply .ent 1 1,
  .apply .div 0 2,  -- h(p)/p
  .apply .ent 2 2,
  .apply .div 0 3,  -- h(b)/b
  .apply .sub 2 0,
  .apply .mul 9 0,  -- U
  .apply .sub 8 6,  -- 1-b
  .apply .log 0 0,
  .apply .sub 11 0, -- -log(1-b)
  .apply .mul 10 10,
  .apply .div 1 0,  -- slope
  .apply .sub 16 15,
  .apply .mul 13 0, -- product*(q-m)
  .apply .mul 0 2,  -- D
  .apply .min 8 0,
  .apply .max 18 0
]

def capQ (Q M : QInterval) : Option QInterval :=
  (runQ Q M penaltyInstructions []).map (fun z=>z.headD (point 0))

theorem real_cap_is_penalty_program (q m : ℝ) :
    (runR q m penaltyInstructions []).headD 0=contrastCap q m := by
  unfold contrastCap
  have E (x : ℝ) : A0 x=h x/x := by
    unfold A0
    rw [FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin,←FranklV22ShiftLateScalar.h_eq_bin]
  rw [E,E]
  simp only [pow_two]
  change max (((0:ℚ):ℝ)) (min (m*(h (q*m)/(q*m)-h (q*q)/(q*q)))
    (((q*m)*(q-m))*((((0:ℚ):ℝ)-log (((1:ℚ):ℝ)-q*q))/((q*m)*(q*m)))))=_
  norm_num only [Rat.cast_ofNat,zero_sub]
  rw [mul_comm q m]

theorem capQ_sound {q m : ℝ} {Q M C : QInterval}
    (hQ : Holds Q q) (hM : Holds M m) (hC : capQ Q M=some C) :
    Holds C (contrastCap q m) := by
  unfold capQ at hC
  cases e : runQ Q M penaltyInstructions [] with
  | none => simp [e] at hC
  | some xs =>
    rw [e] at hC
    have L := run_ok penaltyInstructions hQ hM List.Forall₂.nil e
    rw [←real_cap_is_penalty_program]
    have X : xs.headD (point 0)=C := Option.some.inj hC
    rw [←X]
    cases L with
    | cons J _ => exact J

def paidBox (F T C : QInterval) : QInterval :=
  FranklV22YZIntervals.add F (FranklV22YZIntervals.mul ⟨min 0 T.lo,min 0 T.hi⟩ C)

theorem paidBox_sound {F T C : QInterval} {f t c : ℝ}
    (hF : Holds F f) (hT : Holds T t) (hC : Holds C c) :
    Holds (paidBox F T C) (f+min 0 t*c) := by
  have T' : Holds ⟨min 0 T.lo,min 0 T.hi⟩ (min 0 t) := by
    unfold Holds
    push_cast
    exact ⟨min_le_min le_rfl hT.1,min_le_min le_rfl hT.2⟩
  exact add_ok hF (mul_ok T' hC)

end FranklV22YZEarlyLowerPenaltyIntervals
#print axioms FranklV22YZEarlyLowerPenaltyIntervals.capQ_sound
#print axioms FranklV22YZEarlyLowerPenaltyIntervals.paidBox_sound
