import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

def highPartOutside (P : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => p ∉ P), p^(m.factorization p)

theorem highPartOutside_pos (P : Finset ℕ) (m : ℕ) : 0 < highPartOutside P m := by
  unfold highPartOutside
  apply Finset.prod_pos
  intro p hp
  exact Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

theorem highPartOutside_log (P : Finset ℕ) (m : ℕ) :
    Real.log (highPartOutside P m) =
      ∑ p ∈ m.primeFactors.filter (fun p => p ∉ P), (m.factorization p : ℝ)*Real.log p := by
  unfold highPartOutside
  push_cast
  rw [Real.log_prod]
  · simp only [Real.log_pow]
  · intro p hp
    have hpos := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    exact pow_ne_zero _ (by exact_mod_cast hpos.ne')

theorem actual_factorization_split (P : Finset ℕ) (m : ℕ) (hm : m ≠ 0) :
    (∏ p ∈ P, p^(m.factorization p)) * highPartOutside P m = m := by
  have hs : m.primeFactors.filter (· ∈ P) ⊆ P := fun p hp => (Finset.mem_filter.mp hp).2
  have heq : (∏ p ∈ m.primeFactors.filter (· ∈ P), p^m.factorization p) =
      ∏ p ∈ P, p^m.factorization p := by
    apply Finset.prod_subset hs
    intro p hp h
    have hp0 : p ∉ m.primeFactors := fun hh => h (Finset.mem_filter.mpr ⟨hh,hp⟩)
    have h0 : m.factorization p = 0 := by
      apply Finsupp.not_mem_support_iff.mp
      simpa only [Nat.support_factorization] using hp0
    rw [h0,pow_zero]
  rw [← heq,highPartOutside,Finset.prod_filter_mul_prod_filter_not]
  simpa only [Finsupp.prod, Nat.support_factorization] using Nat.factorization_prod_pow_eq_self hm

/-- A completely concrete version of the source product-counting lemma.
A universal cap D on low exponents and a positive high part ≤H
give at most (D+1)^#P times H integer multiplier products. -/
theorem count_actual_prime_product_profiles (P F : Finset ℕ) (D H : ℕ)
    (hF : ∀ m ∈ F, m ≠ 0 ∧ (∀ p ∈ P, m.factorization p ≤ D) ∧ highPartOutside P m ≤ H) :
    F.card ≤ (D+1)^P.card*H := by
  classical
  let f (m : F) : (P → Fin (D+1)) × Fin H :=
    (fun p => ⟨m.val.factorization p.val, Nat.lt_succ_of_le ((hF m.val m.property).2.1 p.val p.property)⟩,
      ⟨highPartOutside P m.val-1, by
        have hh := (hF m.val m.property).2.2
        have hp := highPartOutside_pos P m.val
        omega⟩)
  have hi : Function.Injective f := by
    intro m n heq
    have hh := congrArg (fun x : (P → Fin (D+1)) × Fin H => x.2.val) heq
    change highPartOutside P m.val-1 = highPartOutside P n.val-1 at hh
    have hhp := highPartOutside_pos P m.val
    have hhn := highPartOutside_pos P n.val
    have hh' : highPartOutside P m.val = highPartOutside P n.val := by omega
    have hlow : (∏ p ∈ P, p^(m.val.factorization p)) = ∏ p ∈ P, p^(n.val.factorization p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have h := congrArg (fun x : (P → Fin (D+1)) × Fin H => (x.1 ⟨p,hp⟩).val) heq
      change m.val.factorization p = n.val.factorization p at h
      rw [h]
    apply Subtype.ext
    rw [← actual_factorization_split P m.val (hF m.val m.property).1,
      ← actual_factorization_split P n.val (hF n.val n.property).1, hlow, hh']
  simpa [Fintype.card_prod, Fintype.card_fun] using Fintype.card_le_of_injective f hi

/-- Actual log multiplier cost bounds each low-prime exponent by
the source's log-cost cap divided by log 2. -/
theorem low_exponent_from_log_cost (m p : ℕ) (hp : p.Prime) (A : ℝ)
    (hA : 0 ≤ A) (h : Real.log m ≤ A) :
    m.factorization p ≤ ⌊A/Real.log 2⌋₊ := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply Nat.le_floor
  apply (le_div_iff₀ h2).2
  by_cases hm : p ∈ m.primeFactors
  · have hlog : Real.log 2 ≤ Real.log (p:ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
    have h1 : (m.factorization p:ℝ)*Real.log (p:ℝ) ≤ Real.log m := by
      rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
      apply Finset.single_le_sum (f := fun q : ℕ => (m.factorization q:ℝ)*Real.log q) _ hm
      intro q hq
      exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast
        (Nat.prime_of_mem_primeFactors hq).one_lt.le))
    exact ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans h1).trans h
  · have he : m.factorization p = 0 := Finsupp.not_mem_support_iff.mp (by
      simpa only [Nat.support_factorization] using hm)
    simpa only [he, Nat.cast_zero, zero_mul] using hA

/-- Literal source product counting from real log budgets, with no
implicit profile-cardinality axiom. -/
theorem count_prime_products_under_log_budgets (P F : Finset ℕ) (A B : ℝ)
    (hA : 0 ≤ A) (hp : ∀ p ∈ P, p.Prime)
    (hF : ∀ m ∈ F, m ≠ 0 ∧ Real.log m ≤ A ∧
      (∑ p ∈ m.primeFactors.filter (fun p => p ∉ P), (m.factorization p : ℝ)*Real.log p) ≤ B) :
    F.card ≤ (⌊A/Real.log 2⌋₊+1)^P.card * ⌊Real.exp B⌋₊ := by
  apply count_actual_prime_product_profiles
  intro m hm
  have h := hF m hm
  refine ⟨h.1, fun p hp' => low_exponent_from_log_cost m p (hp p hp') A hA h.2.1, ?_⟩
  apply Nat.le_floor
  apply (Real.log_le_log_iff (by exact_mod_cast highPartOutside_pos P m) (Real.exp_pos B)).1
  rw [Real.log_exp, highPartOutside_log]
  exact h.2.2

def supportRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

theorem supportRadical_le_low_times_high (P : Finset ℕ) (m : ℕ) (hp : ∀ p ∈ P, p.Prime) :
    supportRadical m ≤ (∏ p ∈ P, p)*highPartOutside P m := by
  unfold supportRadical highPartOutside
  rw [← Finset.prod_filter_mul_prod_filter_not (s := m.primeFactors) (p := fun p => p ∈ P)]
  apply Nat.mul_le_mul
  · apply Finset.prod_le_prod_of_subset_of_one_le'
    · exact fun _ h => (Finset.mem_filter.mp h).2
    · intro p h _
      exact (hp p h).one_lt.le
  · apply Finset.prod_le_prod' 
    intro p h
    have hm : p ∈ m.primeFactors := (Finset.mem_filter.mp h).1
    have hq := Nat.prime_of_mem_primeFactors hm
    have hpow : 1 ≤ m.factorization p := by
      apply Nat.succ_le_of_lt
      apply Nat.pos_of_ne_zero
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hm
    simpa only [pow_one] using pow_le_pow_right₀ hq.one_lt.le hpow

#print axioms count_prime_products_under_log_budgets
#print axioms supportRadical_le_low_times_high

#print axioms count_actual_prime_product_profiles
#print axioms highPartOutside_log
end
end QuantitativePratt
