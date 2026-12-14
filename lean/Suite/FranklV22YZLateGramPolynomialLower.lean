import Suite.FranklV22YZLateOriginalFullGramGap
import Mathlib.Data.Rat.Cast.Order

namespace FranklV22YZLateGramPolynomialLower
open Finset Set Filter
open scoped Topology BigOperators
open FranklV22YZLateOriginalFullGramGap (gramGap gramPart gramPart_tendsto actual_full_gap_from_nearest_edges)
open FranklV22YZLateSizeBiasedTwoPoint (shiftedCoef)
open FranklV22ShiftEntropySeries (coef coef_nonneg)

theorem finite_gram_part_lower {x y : ℝ} (X : x∈Ioc (0:ℝ) 1)
    (Y : y∈Ioc (0:ℝ) 1) (n : ℕ) : gramPart x y n≤gramGap x y := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (gramPart_tendsto X Y) ?_
  filter_upwards [eventually_ge_atTop n] with m nm
  unfold gramPart
  exact sum_le_sum_of_subset_of_nonneg (range_mono nm)
    (fun i _ _=>mul_nonneg (coef_nonneg _) (sq_nonneg _))

def coeffQ : ℕ→ℚ
  | 0 => 0
  | n+1 => 1/((n+1:ℚ)*(n+2))

theorem coeffQ_exact (i : ℕ) : (coeffQ i:ℝ)=shiftedCoef i := by
  cases i with
  | zero => simp [coeffQ,shiftedCoef,coef]
  | succ i => simp [coeffQ,shiftedCoef,coef,Nat.cast_succ,Rat.cast_div,Rat.cast_mul]

def gramPolynomial (a b : ℚ) (n : ℕ) : ℚ :=
  ∑ i∈range n,coeffQ i*(b^i-a^i)^2

theorem gramPolynomial_exact (a b : ℚ) (n : ℕ) :
    (gramPolynomial a b n:ℝ)=gramPart (a:ℝ) (b:ℝ) n := by
  unfold gramPolynomial gramPart
  push_cast
  simp only [coeffQ_exact]

/-- Finite rational positive squares give a cheap box Gram bound. There
are no logarithm or endpoint-limit evaluations in the certificate. -/
theorem gram_from_rational_nearest_edges {x y : ℝ} {a b : ℚ}
    (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1)
    (xa : x≤(a:ℝ)) (ab : a≤b) (byy : (b:ℝ)≤y) (n : ℕ) :
    (gramPolynomial a b n:ℝ)≤gramGap x y := by
  have AB : (a:ℝ)≤b := Rat.cast_le.mpr ab
  have A : (a:ℝ)∈Ioc (0:ℝ) 1 := ⟨X.1.trans_le xa,(AB.trans byy).trans Y.2⟩
  have B : (b:ℝ)∈Ioc (0:ℝ) 1 := ⟨A.1.trans_le AB,byy.trans Y.2⟩
  rw [gramPolynomial_exact]
  exact (finite_gram_part_lower A B n).trans (actual_full_gap_from_nearest_edges X A B Y xa AB byy)

end FranklV22YZLateGramPolynomialLower
#print axioms FranklV22YZLateGramPolynomialLower.gram_from_rational_nearest_edges
