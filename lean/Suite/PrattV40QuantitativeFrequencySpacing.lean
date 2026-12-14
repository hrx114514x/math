import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace QuantitativePratt

/-- The compound frequencies in the manuscript are primitive at the
exact product denominator. -/
theorem two_prime_frequency_primitive (p q a b : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ha0 : 0 < a) (ha : a < p) (hb0 : 0 < b) (hb : b < q) :
    (p*q).Coprime (a*q + b*p) := by
  rw [Nat.coprime_mul_iff_left]
  constructor
  · apply hp.coprime_iff_not_dvd.2
    intro h
    have hf : p ∣ a*q := (Nat.dvd_add_left (dvd_mul_left p b)).1 h
    rcases hp.dvd_mul.mp hf with h1 | h2
    · exact (not_le_of_gt ha) (Nat.le_of_dvd ha0 h1)
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h2)
  · apply hq.coprime_iff_not_dvd.2
    intro h
    rw [Nat.add_comm] at h
    have hf : q ∣ b*p := (Nat.dvd_add_left (dvd_mul_left q a)).1 h
    rcases hq.dvd_mul.mp hf with h1 | h2
    · exact (not_le_of_gt hb) (Nat.le_of_dvd hb0 h1)
    · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h2).symm

/-- Distinct fractions on the torus are separated by at least the inverse
product of their denominators. The integer shift explicitly handles
wrap-around at the origin. -/
theorem rational_grid_spacing (a b z : ℤ) (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (h : (a : ℝ)/d - (b : ℝ)/e - z ≠ 0) :
    1 / ((d : ℝ)*e) ≤ |(a : ℝ)/d - (b : ℝ)/e - z| := by
  let k : ℤ := a*e - b*d - z*d*e
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have heq : (a : ℝ)/d - (b : ℝ)/e - z = (k : ℝ) / ((d : ℝ)*e) := by
    push_cast [k]
    field_simp <;> ring
  have hk : k ≠ 0 := by
    intro h0
    apply h
    simp [heq,h0]
  have hk1 : (1 : ℤ) ≤ |k| := by
    rw [le_abs]
    omega
  have hkR : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk1
  rw [heq, abs_div, abs_of_pos (mul_pos hd' he')]
  exact div_le_div_of_nonneg_right hkR (mul_pos hd' he').le

/-- Equality modulo one of primitive rational frequencies determines
their reduced denominator. The hypothesis is the integral form of this
equality after multiplying by both denominators. -/
theorem primitive_grid_denominator_unique (a b d e : ℕ)
    (hd : d.Coprime a) (he : e.Coprime b)
    (h : a*e ≡ b*d [MOD d*e]) : d = e := by
  have hD : d ∣ a*e := Nat.modEq_zero_iff_dvd.mp <|
    (h.of_mul_right e).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d b))
  have hE : e ∣ b*d := Nat.modEq_zero_iff_dvd.mp <|
    (h.of_mul_left d).symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left e a))
  exact Nat.dvd_antisymm (hd.dvd_of_dvd_mul_left hD) (he.dvd_of_dvd_mul_left hE)

/-- In a fixed ordered pair of prime denominators the numerator
frequencies are unique even after passing to residues modulo one. -/
theorem two_prime_frequency_order_unique (p q a b c d : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ha : a < p) (hc : c < p) (hb : b < q) (hd : d < q)
    (h : a*q+b*p ≡ c*q+d*p [MOD p*q]) :
    a = c ∧ b = d := by
  have hpq : p.Coprime q := hp.coprime_iff_not_dvd.2 (fun h => hne
    ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hpp := (h.of_mul_right q)
  have hqq := h.of_mul_left p
  have hz (r t : ℕ) : r*t ≡ 0 [MOD t] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left t r)
  constructor
  · have hmod := Nat.ModEq.add_right_cancel ((hz b p).trans (hz d p).symm) hpp
    have hmod' := Nat.ModEq.cancel_right_of_coprime hpq hmod
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using hmod'
  · have hmod := Nat.ModEq.add_left_cancel ((hz a q).trans (hz c q).symm) hqq
    have hmod' := Nat.ModEq.cancel_right_of_coprime hpq.symm hmod
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] using hmod'

/-- Each two-prime frequency in the source has only the two listed
representations, from interchanging the two prime coordinates. -/
theorem two_prime_frequency_at_most_two (p q r s a b c d : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hrs : r ≠ s)
    (ha : 0 < a ∧ a < p) (hb : 0 < b ∧ b < q)
    (hc : 0 < c ∧ c < r) (hd : 0 < d ∧ d < s)
    (h : (a*q+b*p)*(r*s) ≡ (c*s+d*r)*(p*q) [MOD (p*q)*(r*s)]) :
    (p = r ∧ q = s ∧ a = c ∧ b = d) ∨ (p = s ∧ q = r ∧ a = d ∧ b = c) := by
  have he := primitive_grid_denominator_unique _ _ _ _
    (two_prime_frequency_primitive p q a b hp hq hpq ha.1 ha.2 hb.1 hb.2)
    (two_prime_frequency_primitive r s c d hr hs hrs hc.1 hc.2 hd.1 hd.2) h
  have hdiv : p ∣ r*s := he ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp hdiv with hpr | hps
  · have hepr := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    subst r
    have heqs := Nat.eq_of_mul_eq_mul_left hp.pos he
    subst s
    have hh := h.mul_right_cancel' (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
    obtain ⟨h1,h2⟩ := two_prime_frequency_order_unique p q a b c d hp hq hpq
      ha.2 hc.2 hb.2 hd.2 hh
    exact Or.inl ⟨rfl,rfl,h1,h2⟩
  · have heps := (Nat.prime_dvd_prime_iff_eq hp hs).mp hps
    subst s
    rw [Nat.mul_comm r p] at he h
    have heqr := Nat.eq_of_mul_eq_mul_left hp.pos he
    subst r
    have hh := h.mul_right_cancel' (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
    rw [Nat.add_comm (c*p) (d*q)] at hh
    obtain ⟨h1,h2⟩ := two_prime_frequency_order_unique p q a b d c hp hq hpq
      ha.2 hd.2 hb.2 hc.2 hh
    exact Or.inr ⟨rfl,rfl,h1,h2⟩

#print axioms two_prime_frequency_at_most_two

#print axioms primitive_grid_denominator_unique
#print axioms two_prime_frequency_order_unique

#print axioms two_prime_frequency_primitive
#print axioms rational_grid_spacing
end QuantitativePratt
