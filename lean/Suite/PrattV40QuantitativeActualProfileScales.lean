import Suite.PrattV40QuantitativeExponentialProfiles
import Suite.PrattV40QuantitativeProfileLimits

namespace QuantitativePratt
open Filter
open scoped BigOperators Topology
noncomputable section

theorem prime_card_le_cutoff (P : Finset ℕ) (R : ℝ) (hR : 0 ≤ R)
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ R) : (P.card : ℝ) ≤ R := by
  classical
  let f := fun n : ℕ => n-1
  have hSub : P.image f ⊆ Finset.range ⌊R⌋₊ := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
    have h1 := (hP p hp).1.pos
    have h2 := Nat.le_floor ((hP p hp).2)
    exact Finset.mem_range.mpr (by dsimp [f]; omega)
  have hi : Set.InjOn f (↑P : Set ℕ) := by
    intro p hp q hq he
    have h1 := (hP p hp).1.pos
    have h2 := (hP q hq).1.pos
    dsimp [f] at he
    omega
  have h := Finset.card_le_card hSub
  rw [Finset.card_image_of_injOn hi, Finset.card_range] at h
  exact (by exact_mod_cast h : (P.card:ℝ) ≤ ⌊R⌋₊).trans (Nat.floor_le hR)

/-- Both source subproduct bounds for light continuations, including the
actual radical, uniformly for the finite product set and low-prime set. -/
theorem light_continuation_profile_exponential (eta eps : ℝ) (h : eta < eps) :
    ∀ᶠ v : ℝ in atTop, ∀ P F : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ Real.sqrt v) →
      (∀ m ∈ F, m ≠ 0 ∧ Real.log m ≤ v^2 ∧
        (∑ p ∈ m.primeFactors.filter (fun p => p ∉ P), (m.factorization p:ℝ)*Real.log p) ≤ eta*v) →
      (F.card : ℝ) ≤ Real.exp (eps*v) ∧
        ∀ m ∈ F, (supportRadical m : ℝ) ≤ Real.exp (eps*v) := by
  filter_upwards [eventually_ge_atTop (4:ℝ), continuation_profile_log_little (eps-eta) (by linarith)]
    with v hv hE
  intro P F hP hF
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hv0 : 0 ≤ v := by linarith
  have hb : v ≤ 1+v^2/Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlog1 hv0
    have hd : v ≤ v^2/Real.log 2 := (le_div_iff₀ hlog).2 (by nlinarith)
    linarith
  have hb0 : 0 ≤ Real.log (1+v^2/Real.log 2) := Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hlog.le))
  have hp : ∀ p ∈ P, p.Prime := fun p h => (hP p h).1
  have hE' := (mul_le_mul_of_nonneg_right (prime_card_le_cutoff P _ (Real.sqrt_nonneg _) hP) hb0).trans hE
  have hsize : (eps-eta)*v + eta*v = eps*v := by ring
  constructor
  · simpa only [hsize] using exponential_product_profile_bound P F (v^2) (eta*v) ((eps-eta)*v)
      (sq_nonneg _) hp hE' hF
  · intro m hm
    have hcut (p : ℕ) (hp : p ∈ P) : (p:ℝ) ≤ 1+v^2/Real.log 2 :=
      ((hP p hp).2.trans ((Real.sqrt_le_left hv0).2 (by nlinarith))).trans hb
    simpa only [hsize] using exponential_support_radical_bound P m (v^2) (eta*v) ((eps-eta)*v)
      (sq_nonneg _) hp hcut hE' (hF m hm).2.2

/-- The source qualifying prefix budgets, at scale x=n_i, produce
at most exp(2 eta x) products and radical at most exp(2 eta x). -/
theorem qualifying_prefix_profile_exponential (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ x : ℝ in atTop, ∀ P F : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ Real.sqrt (Real.log x)) →
      (∀ m ∈ F, m ≠ 0 ∧ Real.log m ≤ x^2 ∧
        (∑ p ∈ m.primeFactors.filter (fun p => p ∉ P), (m.factorization p:ℝ)*Real.log p) ≤ eta*x) →
      (F.card : ℝ) ≤ Real.exp (2*eta*x) ∧
        ∀ m ∈ F, (supportRadical m : ℝ) ≤ Real.exp (2*eta*x) := by
  filter_upwards [eventually_ge_atTop (4:ℝ), prefix_profile_log_little eta heta] with x hx hE
  intro P F hP hF
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hx0 : 0 ≤ x := by linarith
  have hb : x ≤ 1+x^2/Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlog1 hx0
    have hd : x ≤ x^2/Real.log 2 := (le_div_iff₀ hlog).2 (by nlinarith)
    linarith
  have hb0 : 0 ≤ Real.log (1+x^2/Real.log 2) := Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hlog.le))
  have hp : ∀ p ∈ P, p.Prime := fun p h => (hP p h).1
  have hE' := (mul_le_mul_of_nonneg_right (prime_card_le_cutoff P _ (Real.sqrt_nonneg _) hP) hb0).trans hE
  have hsize : eta*x + eta*x = 2*eta*x := by ring
  constructor
  · simpa only [hsize] using exponential_product_profile_bound P F (x^2) (eta*x) (eta*x)
      (sq_nonneg _) hp hE' hF
  · intro m hm
    have hsqrt : Real.sqrt (Real.log x) ≤ Real.sqrt x :=
      Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)])
    have hcut (p : ℕ) (hp : p ∈ P) : (p:ℝ) ≤ 1+x^2/Real.log 2 :=
      (((hP p hp).2.trans hsqrt).trans ((Real.sqrt_le_left hx0).2 (by nlinarith))).trans hb
    simpa only [hsize] using exponential_support_radical_bound P m (x^2) (eta*x) (eta*x)
      (sq_nonneg _) hp hcut hE' (hF m hm).2.2

#print axioms prime_card_le_cutoff
#print axioms light_continuation_profile_exponential
#print axioms qualifying_prefix_profile_exponential
end
end QuantitativePratt
