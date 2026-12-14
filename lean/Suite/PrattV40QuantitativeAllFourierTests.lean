import Suite.PrattV40QuantitativeActualFourier
import Suite.PrattV40QuantitativeSamePrime
import Suite.PrattV40QuantitativeCrossPrime

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

theorem actual_single_time_all_products_fourier {β : Type*}
    (U : Finset β) (F : Finset SingleFrequencyIndex) (L : ℕ) (hL : 0 < L)
    (hF : ∀ i ∈ F, i.Good L) (M : β → ℕ) (f : β → ℕ → ℝ)
    (R : ℝ) (hR : 0 ≤ R)
    (hM : ∀ v ∈ U, 0 < M v ∧ 2*(L:ℝ)^6 ≤ M v)
    (hf : ∀ v ∈ U, ∀ c < M v, 0 ≤ f v c ∧ f v c ≤ R/(M v : ℝ))
    (htot : (∑ v ∈ U, ∑ c ∈ Finset.range (M v), f v c) ≤ 1) :
    (∑ i ∈ F, ‖∑ v ∈ U, ∑ c ∈ Finset.range (M v),
      (f v c : ℂ) * circlePhase i.angle^c‖^2) ≤ 2*R*(U.card:ℝ) := by
  let G := fun v (i : SingleFrequencyIndex) => ∑ c ∈ Finset.range (M v),
    (f v c : ℂ) * circlePhase i.angle^c
  let m := fun v => ∑ c ∈ Finset.range (M v), f v c
  have h := assemble_product_fourier_bound F U G m R (by
    intro v hv
    exact actual_single_time_fixed_product_fourier F L (M v) hL
      (hM v hv).1 (hM v hv).2 hF (f v) R hR (hf v hv))
  exact h.trans ((mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq (by ring))

/-- Source same-prime off-diagonal test, summing the true CRT-supported
two-time mass over all available product parts. -/
theorem same_prime_all_products_mass {β : Type*} (U : Finset β)
    (p x : ℕ) (hp : p.Prime) (M N : β → ℕ) (R : ℝ) (hR : 0 ≤ R)
    (hP : ∀ v ∈ U, ¬p ∣ M v)
    (hM : ∀ v ∈ U, p ≤ M v) (hN : ∀ v ∈ U, 0 < N v)
    (f : β → ℕ × ℕ → ℝ) (hf : ∀ v ∈ U, ∀ cd, f v cd ≤ R / ((M v:ℝ)*N v)) :
    (∑ v ∈ U, ∑ cd ∈ ((Finset.range (M v)).product (Finset.range (N v))).filter
      (fun cd => 0 < cd.2 ∧ cd.1 ≡ x [MOD p] ∧ cd.1 + M v * cd.2 ≡ x [MOD p]), f v cd) ≤
      2*R*(U.card:ℝ)/(p:ℝ)^2 := by
  calc
    _ ≤ ∑ _v ∈ U, 2*R/(p:ℝ)^2 := Finset.sum_le_sum (fun v hv =>
      same_prime_offset_mass p (M v) (N v) x hp (hP v hv) (hM v hv) (hN v hv) (f v) R hR (hf v hv))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]; ring

/-- Source cross-prime pointwise hit budget, including the possible
same-time case (D=0). -/
theorem distinct_prime_all_products_mass {β : Type*} (U : Finset β)
    (p q x y : ℕ) (hpq : p.Coprime q) (hp : 0 < p) (hq : 0 < q)
    (M N : β → ℕ) (R : ℝ) (hR : 0 ≤ R) (hM : ∀ v ∈ U, p*q ≤ M v) (hN : ∀ v ∈ U, 0 < N v)
    (f : β → ℕ × ℕ → ℝ) (hf : ∀ v ∈ U, ∀ cd, f v cd ≤ R / ((M v:ℝ)*N v)) :
    (∑ v ∈ U, ∑ cd ∈ ((Finset.range (M v)).product (Finset.range (N v))).filter
      (fun cd => cd.1 ≡ x [MOD p] ∧ cd.1 + M v * cd.2 ≡ y [MOD q]), f v cd) ≤
      2*R*(U.card:ℝ)/((p:ℝ)*q) := by
  calc
    _ ≤ ∑ _v ∈ U, 2*R/((p:ℝ)*q) := Finset.sum_le_sum (fun v hv =>
      distinct_prime_offset_mass p q (M v) (N v) x y hpq hp hq (hM v hv) (hN v hv) (f v) R hR (hf v hv))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]; ring

#print axioms actual_single_time_all_products_fourier
#print axioms same_prime_all_products_mass
#print axioms distinct_prime_all_products_mass
end
end QuantitativePratt
