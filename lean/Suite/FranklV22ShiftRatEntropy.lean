import Suite.FranklV22ShiftRatLog
import Suite.FranklV22ShiftJoinNumbers

namespace FranklV22ShiftRatEntropy
open FranklV22ShiftRatLog FranklV22ShiftEntropyConcave Real

def validLog (x : ℚ) : Prop := 0<x ∧ 1≤normalized x
instance (x : ℚ) : Decidable (validLog x) := by unfold validLog; infer_instance

def valid (x : ℚ) : Prop :=
  x=0 ∨ x=1 ∨ (validLog x ∧ validLog (1-x))
instance (x : ℚ) : Decidable (valid x) := by unfold valid; infer_instance

def Hlo (x : ℚ) : ℚ :=
  if x=0 ∨ x=1 then 0 else -x*upper x-(1-x)*upper (1-x)

def Hhi (x : ℚ) : ℚ :=
  if x=0 ∨ x=1 then 0 else -x*lower x-(1-x)*lower (1-x)

theorem bounded_h (x : ℚ) (hx : valid x) :
    (Hlo x : ℝ)≤h (x:ℝ) ∧ h (x:ℝ)≤(Hhi x : ℝ) := by
  rcases hx with rfl | rfl | ⟨h₁,h₂⟩
  · simp [Hlo,Hhi,h]
  · simp [Hlo,Hhi,h]
  have h₁' := directed_log x h₁.1 h₁.2
  have h₂' := directed_log (1-x) h₂.1 h₂.2
  have hp : (0:ℝ)<(x:ℝ) := by exact_mod_cast h₁.1
  have hc : 0<1-(x:ℝ) := by exact_mod_cast h₂.1
  have hn : ¬ (x=0 ∨ x=1) := by
    rintro (rfl|rfl)
    · exact (lt_irrefl _) h₁.1
    · have h₂ := h₂.1
      norm_num at h₂
  unfold Hlo Hhi h
  simp only [if_neg hn]
  push_cast at h₂' ⊢
  constructor
  · exact sub_le_sub (mul_le_mul_of_nonpos_left h₁'.2 (neg_nonpos.mpr hp.le))
      (mul_le_mul_of_nonneg_left h₂'.2 hc.le)
  · exact sub_le_sub (mul_le_mul_of_nonpos_left h₁'.1 (neg_nonpos.mpr hp.le))
      (mul_le_mul_of_nonneg_left h₂'.1 hc.le)

end FranklV22ShiftRatEntropy
#print axioms FranklV22ShiftRatEntropy.bounded_h
