import Suite.PrattV40QuantitativeCircleGram
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace QuantitativePratt

/-- Equality of the elementary circle phases with the manuscript's genuine
finite residue characters; no comparison between different Fourier models is assumed. -/
theorem stdAddChar_nat_mul_circlePhase (p : ℕ) [NeZero p] (a c : ℕ) :
    ZMod.stdAddChar ((a:ZMod p)*(c:ZMod p)) = circlePhase (((a:ℝ)/p)*c) := by
  have he : (a:ZMod p)*(c:ZMod p) = (((a*c:ℕ):ℤ):ZMod p) := by
    push_cast
    rfl
  rw [he,ZMod.stdAddChar_coe]
  unfold circlePhase unitPhase
  congr 1
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem additive_circle_phase_two_residue_char (p q : ℕ) [NeZero p] [NeZero q]
    (a b c M d : ℕ) :
    (ZMod.stdAddChar ((a:ZMod p)*(c:ZMod p)) *
      ZMod.stdAddChar ((b:ZMod q)*((c+M*d:ℕ):ZMod q))) =
      circlePhase (((a:ℝ)/p)*c+((b:ℝ)/q)*((c:ℝ)+M*d)) := by
  rw [stdAddChar_nat_mul_circlePhase,stdAddChar_nat_mul_circlePhase]
  unfold circlePhase
  rw [← unitPhase_add]
  congr 1
  push_cast
  ring

#print axioms stdAddChar_nat_mul_circlePhase
#print axioms additive_circle_phase_two_residue_char
end QuantitativePratt
