import Suite.PrattV40QuantitativePhaseChord
import Suite.PrattV40QuantitativeCirclePacking

namespace QuantitativePratt
open scoped BigOperators ComplexConjugate
noncomputable section

def circlePhase (t : ℝ) : ℂ := unitPhase (2*Real.pi*t)

theorem circlePhase_signed_eq (x y : ℝ) :
    circlePhase (circleSignedOffset x y) = circlePhase (y-x) := by
  unfold circleSignedOffset circlePhase
  split_ifs
  · rw [show 2*Real.pi*(y-x-1) = (2*Real.pi*(y-x))-2*Real.pi by ring, unitPhase_neg_period]
  · rw [show 2*Real.pi*(y-x+1) = (2*Real.pi*(y-x))+2*Real.pi by ring, unitPhase_period]
  · rfl

theorem circle_phase_gram (x y : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, conj (circlePhase x^j) * circlePhase y^j) =
      ∑ j ∈ Finset.range n, circlePhase (circleSignedOffset x y)^j := by
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow, ← mul_pow, circlePhase_signed_eq]
  unfold circlePhase
  rw [← unitPhase_neg_conj, ← unitPhase_add]
  congr 2
  ring

theorem circle_phase_gram_offdiag (x y : ℝ) (n : ℕ)
    (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1)
    (hd : 0 < |circleSignedOffset x y|) :
    ‖∑ j ∈ Finset.range n, conj (circlePhase x^j) * circlePhase y^j‖ ≤
      1/(2*|circleSignedOffset x y|) := by
  rw [circle_phase_gram]
  let t := circleSignedOffset x y
  have hpi := Real.pi_pos
  have hp : 0 < 2*Real.pi := by positivity
  have h0 : 2*Real.pi*t ≠ 0 := mul_ne_zero hp.ne' (abs_pos.mp hd)
  have H := finite_phase_geom_bound_abs (2*Real.pi*t) n h0 (by
    rw [abs_mul,abs_of_pos hp]
    have hh := circleSignedOffset_abs_le_half x y hx hy
    have H := mul_le_mul_of_nonneg_left hh hp.le
    dsimp [t]
    linarith)
  change ‖∑ j ∈ Finset.range n, unitPhase (2*Real.pi*t)^j‖ ≤ 1/(2*|t|)
  refine H.trans_eq ?_
  rw [abs_mul,abs_of_pos hp]
  field_simp <;> ring

theorem circle_phase_gram_diag (x : ℝ) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, conj (circlePhase x^j) * circlePhase x^j‖ = n := by
  rw [circle_phase_gram]
  have h0 : circleSignedOffset x x = 0 := by norm_num [circleSignedOffset]
  rw [h0]
  simp [circlePhase,unitPhase]

theorem circle_phase_gram_symm (x y : ℝ) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, conj (circlePhase x^j) * circlePhase y^j‖ =
      ‖∑ j ∈ Finset.range n, conj (circlePhase y^j) * circlePhase x^j‖ := by
  rw [← Complex.norm_conj (∑ j ∈ Finset.range n, conj (circlePhase x ^ j) * circlePhase y ^ j)]
  simp only [map_sum, map_mul (starRingEnd ℂ), Complex.conj_conj]
  simp only [mul_comm (circlePhase x ^ _)]

#print axioms circle_phase_gram_offdiag
#print axioms circle_phase_gram_diag
#print axioms circle_phase_gram_symm
end
end QuantitativePratt
