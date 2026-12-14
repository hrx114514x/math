import Suite.PrattV14CosetUniform
import Suite.PrattV14FrequencyConditioning

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem cauchy_uniform_mean_sq {α : Type*} [Fintype α] [Nonempty α] (f : α→ℝ) :
    ((∑ a,f a)/(Fintype.card α:ℝ))^2 ≤ (∑ a,(f a)^2)/(Fintype.card α:ℝ) := by
  classical
  let D : ℝ := Fintype.card α
  have hD : 0<D := by
    change 0<(Fintype.card α:ℝ)
    exact_mod_cast Fintype.card_pos (α:=α)
  have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) f (fun _=> (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at H
  change ((∑ a,f a)/D)^2 ≤ (∑ a,f a^2)/D
  rw [div_pow]
  calc
    _ ≤ ((∑ a,f a^2)*D)/(D^2) := div_le_div_of_nonneg_right H (by positivity)
    _ = _ := by field_simp [hD.ne'] <;> ring

/-- Taking absolute values costs square root of the true congruent-pair
    budget under the literal uniform coset law. -/
theorem true_frequency_coset_mean_abs (d c k M : ℕ) [NeZero d] [NeZero c] (hk : k<c)
    (S : Finset ℕ) (hS : ∀ m∈S,m≤2*M) :
    (∑ a : {a : ZMod (d*c) // a.val%c=k},
        ‖∑ m∈S,ZMod.stdAddChar (a.val*(m:ZMod (d*c)))‖)/
      (Fintype.card {a : ZMod (d*c) // a.val%c=k}:ℝ) ≤
      Real.sqrt ((S.card:ℝ)*(1+((2*M/d:ℕ):ℝ))) := by
  let A := {a : ZMod (d*c) // a.val%c=k}
  letI : Nonempty A := ⟨modularCosetEquiv d c k hk (0:ZMod d)⟩
  apply Real.le_sqrt_of_sq_le
  exact (cauchy_uniform_mean_sq (α:=A) (fun a =>
    ‖∑ m∈S,ZMod.stdAddChar (a.val*(m:ZMod (d*c)))‖)).trans
    (true_frequency_coset_energy d c k M hk S hS)

/-- Useful quantitative form: a free coset denominator at least B
    decreases the normalized absolute Fourier mass by a factor √B. -/
theorem true_frequency_coset_saving (d c k M : ℕ) [NeZero d] [NeZero c] (hk : k<c)
    (S : Finset ℕ) (hS : ∀ m∈S,m≤2*M) (hcard : S.card≤2*M)
    (B : ℝ) (hB₁ : 1≤B) (hBM : B≤M) (hBd : B≤d) :
    (∑ a : {a : ZMod (d*c) // a.val%c=k},
        ‖∑ m∈S,ZMod.stdAddChar (a.val*(m:ZMod (d*c)))‖)/
      (Fintype.card {a : ZMod (d*c) // a.val%c=k}:ℝ) ≤
      Real.sqrt 6*(M:ℝ)/Real.sqrt B := by
  have hB : 0<B := lt_of_lt_of_le zero_lt_one hB₁
  have hd : 0<(d:ℝ) := hB.trans_le hBd
  have HM : 0≤(M:ℝ) := by positivity
  have hC : (S.card:ℝ)≤2*(M:ℝ) := by exact_mod_cast hcard
  have hDiv : ((2*M/d:ℕ):ℝ) ≤ 2*(M:ℝ)/(d:ℝ) := by
    apply (le_div_iff₀ hd).mpr
    exact_mod_cast (Nat.div_mul_le_self (2*M) d)
  have hDiv' : 2*(M:ℝ)/(d:ℝ)≤2*(M:ℝ)/B :=
    div_le_div_of_nonneg_left (by positivity) hB hBd
  have hb : 1≤(M:ℝ)/B := by
    apply (le_div_iff₀ hB).mpr
    simpa using hBM
  have Hterm : 1+((2*M/d:ℕ):ℝ)≤3*(M:ℝ)/B := by
    calc
      _ ≤ 1+2*(M:ℝ)/B := add_le_add_left (hDiv.trans hDiv') 1
      _ ≤ (M:ℝ)/B+2*(M:ℝ)/B := add_le_add_right hb _
      _ = _ := by ring
  have HH : (S.card:ℝ)*(1+((2*M/d:ℕ):ℝ)) ≤ 6*(M:ℝ)^2/B := by
    have h := mul_le_mul hC Hterm (by positivity) (by positivity)
    convert h using 1 <;> ring
  apply (true_frequency_coset_mean_abs d c k M hk S hS).trans
  apply (Real.sqrt_le_sqrt HH).trans_eq
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num),Real.sqrt_sq HM]

#print axioms true_frequency_coset_mean_abs
#print axioms true_frequency_coset_saving
end
end Pratt
