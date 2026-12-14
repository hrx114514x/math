import Suite.FranklV22YZB23K6Head
import Suite.FranklV22YZB23K6ActualMomentTail
namespace FranklV22YZB23K6PositiveMoment
open Real Set
open FranklV22YZIntervals
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZB23K6Head (B1 val_B1)
open FranklV22YZB23K6Moment (b)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZB23K6ActualMomentTail (actual_M)
open FranklV22YZB22Support (coeff4)
def pass (Q : QInterval) : Bool :=
  match fastCentered B1 (point 0) Q with
  | none => false
  | some J => decide (0<J.lo)
def check : ℕ→QInterval→Bool
  | 0,Q => pass Q
  | n+1,Q => pass Q || (check n (left Q) && check n (right Q))
theorem check_sound (n : ℕ) {Q : QInterval} {q : ℝ} (HQ : Holds Q q)
    (QR : q∈Icc (0.629:ℝ) 0.800) (H : check n Q=true) : 0<b q 0 := by
  have P {Q : QInterval} (HQ : Holds Q q) (U : pass Q=true) : 0<b q 0 := by
    unfold pass at U
    cases E : fastCentered B1 (point 0) Q with
    | none => simp [E] at U
    | some J =>
      rw [E,decide_eq_true_eq] at U
      have A := (fastCentered_sound B1 (point 0) Q E (point_ok 0) HQ).1
      rw [val_B1 QR] at A
      exact (Rat.cast_pos.mpr U).trans_le A
  induction n generalizing Q with
  | zero => exact P HQ H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with A|A
    · exact P HQ A
    obtain ⟨B,C⟩ := Bool.and_eq_true_iff.mp A
    rcases box_cases HQ with L|R
    · exact ih L B
    · exact ih R C
def Qb : QInterval := ⟨0.629,0.700⟩
theorem cert : check 7 Qb=true := by native_decide
theorem actual_b_nonneg {q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) (n : ℕ) : 0≤b q n := by
  rcases n with _ | (_ | n)
  · have H : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
    exact (check_sound 7 H ⟨Q.1,by linarith [Q.2]⟩ cert).le
  · have C : 0≤coeff4 q := by unfold coeff4; linarith [Q.1]
    simp [b]
    exact add_nonneg (div_nonneg actual_M.1 (by norm_num)) C
  · have H : n+1+1≠0 := by omega
    have J : n+1+1≠1 := by omega
    simp only [b,H,J,if_false,sub_zero,add_zero]
    exact div_nonneg actual_M.1 (by positivity)
end FranklV22YZB23K6PositiveMoment
#print axioms FranklV22YZB23K6PositiveMoment.actual_b_nonneg

