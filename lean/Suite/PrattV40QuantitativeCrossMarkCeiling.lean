import Suite.PrattV40QuantitativeCrossMarks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

/-- Integer thresholds implement the source's real n_a^0.93 test
exactly, rather than silently weakening it by an additive one. -/
theorem real_cross_mark_ceil_iff (s : ℝ) (k : ℕ) :
    (⌈s⌉₊ ≤ k) ↔ s ≤ (k:ℝ) := Nat.ceil_le

theorem unmarked_cross_degree_below_source (s : ℝ) (k : ℕ)
    (h : ¬⌈s⌉₊ ≤ k) : (k:ℝ) < s :=
  lt_of_not_ge (fun hh => h ((real_cross_mark_ceil_iff s k).mpr hh))

theorem source_cross_mark_threshold_proportion {α β : Type*} [Fintype β]
    (X : α → Type*) (G : Finset α) (S : ∀ p, Finset (X p × β))
    (x : ∀ p, X p) (s : ℝ) (hs : 0 < s)
    (hb : 0 < Fintype.card β) :
    ((((Finset.univ : Finset β).filter
      (fun z => s ≤ ((G.filter (fun p => (x p,z) ∈ S p)).card:ℝ))).card : ℕ) : ℝ) /
        Fintype.card β ≤ (∑ p ∈ G, (S p).card / (Fintype.card β : ℝ)) / s := by
  let r := ⌈s⌉₊
  have hr : 0 < r := by
    have hh := Nat.le_ceil s
    change s ≤ (r:ℝ) at hh
    exact_mod_cast hs.trans_le hh
  have hh := cross_mark_proportion_fixed_earlier X G S x r hr hb
  have hEq : (Finset.univ : Finset β).filter
      (fun z => s ≤ ((G.filter (fun p => (x p,z) ∈ S p)).card:ℝ)) =
      Finset.univ.filter (fun z => r ≤ (G.filter (fun p => (x p,z) ∈ S p)).card) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (real_cross_mark_ceil_iff s _).symm
  rw [hEq]
  have hS : 0 ≤ ∑ p ∈ G, ((S p).card:ℝ)/(Fintype.card β:ℝ) :=
    Finset.sum_nonneg (fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hsr : s ≤ (r:ℝ) := Nat.le_ceil s
  exact hh.trans (div_le_div_of_nonneg_left hS hs hsr)

#print axioms unmarked_cross_degree_below_source
#print axioms source_cross_mark_threshold_proportion
end
end QuantitativePratt
