import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace FranklV22YZWeightedCross
theorem log_path {I : Type*} (s : Finset I) (x : I → ℝ) (hx : ∀ i ∈ s, x i ≠ 0) :
    Real.log (∏ i ∈ s, x i) = ∑ i ∈ s, Real.log (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsub : ∀ j ∈ s, x j ≠ 0 := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Real.log_mul (hx i (Finset.mem_insert_self i s)) (Finset.prod_ne_zero_iff.mpr hsub), ih hsub]
theorem weighted_cross_path {I Ω : Type*} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (x : Ω → I → ℝ)
    (hx : ∀ o : Ω, w o ≠ 0 → ∀ i, x o i ≠ 0) :
    ∑ o, w o * (-Real.log (∏ i, x o i)) = ∑ i, ∑ o, w o * (-Real.log (x o i)) := by
  have h : ∀ o, w o * (-Real.log (∏ i, x o i)) = ∑ i, w o * (-Real.log (x o i)) := by
    intro o
    by_cases ho : w o = 0
    · simp [ho]
    · rw [log_path Finset.univ (x o) (fun i _ => hx o ho i), ← Finset.sum_neg_distrib, Finset.mul_sum]
  simp_rw [h]
  exact Finset.sum_comm
theorem weighted_bit_split {I Ω : Type*} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (p q : Ω → I → ℝ) :
    (∑ i, ∑ o, w o * (-p o i * Real.log (q o i) -
       (1-p o i) * Real.log (1-q o i))) =
      (∑ i, ∑ o, w o * (-p o i * Real.log (p o i) -
        (1-p o i) * Real.log (1-p o i))) +
      (∑ i, ∑ o, w o * (p o i * (Real.log (p o i)-Real.log (q o i)) +
        (1-p o i) * (Real.log (1-p o i)-Real.log (1-q o i)))) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  ring
end FranklV22YZWeightedCross
#print axioms FranklV22YZWeightedCross.weighted_cross_path
#print axioms FranklV22YZWeightedCross.weighted_bit_split
