import Suite.PrattV40QuantitativeActualProfiles

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

theorem exponential_profile_base (P : Finset ℕ) (A E : ℝ) (hA : 0 ≤ A)
    (hE : (P.card : ℝ)*Real.log (1+A/Real.log 2) ≤ E) :
    (1+A/Real.log 2)^P.card ≤ Real.exp E := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos E)).1
  rw [Real.log_pow,Real.log_exp]
  exact hE

theorem exponential_product_profile_bound (P F : Finset ℕ) (A B E : ℝ)
    (hA : 0 ≤ A) (hp : ∀ p ∈ P, p.Prime)
    (hE : (P.card : ℝ)*Real.log (1+A/Real.log 2) ≤ E)
    (hF : ∀ m ∈ F, m ≠ 0 ∧ Real.log m ≤ A ∧
      (∑ p ∈ m.primeFactors.filter (fun p => p ∉ P), (m.factorization p : ℝ)*Real.log p) ≤ B) :
    (F.card : ℝ) ≤ Real.exp (E+B) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow := Nat.floor_le (div_nonneg hA hlog.le)
  have hhigh := Nat.floor_le (Real.exp_pos B).le
  have hcount := count_prime_products_under_log_budgets P F A B hA hp hF
  have hC : (F.card:ℝ) ≤ ((⌊A/Real.log 2⌋₊:ℝ)+1)^P.card * (⌊Real.exp B⌋₊:ℝ) := by
    exact_mod_cast hcount
  have hD : ((⌊A/Real.log 2⌋₊:ℕ):ℝ)+1 ≤ 1 + A/Real.log 2 := by linarith
  calc
    _ ≤ _ := hC
    _ ≤ (1+A/Real.log 2)^P.card * Real.exp B :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hD _) hhigh (by positivity) (by positivity)
    _ ≤ Real.exp E * Real.exp B :=
      mul_le_mul_of_nonneg_right (exponential_profile_base P A E hA hE) (Real.exp_pos B).le
    _ = _ := (Real.exp_add _ _).symm

theorem exponential_support_radical_bound (P : Finset ℕ) (m : ℕ) (A B E : ℝ)
    (hA : 0 ≤ A) (hp : ∀ p ∈ P, p.Prime)
    (hP : ∀ p ∈ P, (p:ℝ) ≤ 1+A/Real.log 2)
    (hE : (P.card : ℝ)*Real.log (1+A/Real.log 2) ≤ E)
    (hB : (∑ p ∈ m.primeFactors.filter (fun p => p ∉ P),
      (m.factorization p : ℝ)*Real.log p) ≤ B) :
    (supportRadical m : ℝ) ≤ Real.exp (E+B) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhigh : (highPartOutside P m : ℝ) ≤ Real.exp B := by
    apply (Real.log_le_log_iff (by exact_mod_cast highPartOutside_pos P m) (Real.exp_pos B)).1
    rw [Real.log_exp, highPartOutside_log]
    exact hB
  have hlow : (∏ p ∈ P, (p:ℝ)) ≤ (1+A/Real.log 2)^P.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p _ => by positivity) hP
  calc
    _ ≤ (∏ p ∈ P, (p:ℝ))*highPartOutside P m := by
      rw [← Nat.cast_prod]
      exact_mod_cast supportRadical_le_low_times_high P m hp
    _ ≤ (1+A/Real.log 2)^P.card * Real.exp B := mul_le_mul hlow hhigh (by positivity) (by positivity)
    _ ≤ Real.exp E * Real.exp B :=
      mul_le_mul_of_nonneg_right (exponential_profile_base P A E hA hE) (Real.exp_pos B).le
    _ = _ := (Real.exp_add _ _).symm

#print axioms exponential_product_profile_bound
#print axioms exponential_support_radical_bound
end
end QuantitativePratt
