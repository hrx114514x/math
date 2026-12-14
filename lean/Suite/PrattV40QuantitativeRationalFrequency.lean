import Suite.PrattV40QuantitativeFrequencySpacing
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

/-- Two distinct normalized rational frequencies with denominators
at most L² have the exact torus separation used by the source. -/
theorem normalized_rational_spacing
    (u v : ℝ) (a b k l : ℤ) (d e : ℕ) (L : ℝ)
    (hL : 0 < L) (hd : 0 < d) (he : 0 < e) (hd' : (d:ℝ) ≤ L^2) (he' : (e:ℝ) ≤ L^2)
    (hu : 0 ≤ u ∧ u < 1) (hv : 0 ≤ v ∧ v < 1) (hne : u ≠ v)
    (hu' : u = (a:ℝ)/d-k) (hv' : v = (b:ℝ)/e-l) (z : ℤ) :
    1/L^4 ≤ |u-v-z| := by
  have ht : u-v-z ≠ 0 := by
    intro h
    have h₁ : (z : ℝ) < 1 := by linarith [hu.2,hv.1]
    have h₂ : -(1 : ℝ) < z := by linarith [hu.1,hv.2]
    have hz₁ : z < 1 := by exact_mod_cast h₁
    have hz₂ : -1 < z := by exact_mod_cast h₂
    have hz0 : z = 0 := by omega
    apply hne
    simp only [hz0, Int.cast_zero, sub_zero, sub_eq_zero] at h
    exact h
  have hshift : u-v-z = (a:ℝ)/d-(b:ℝ)/e-(z+k-l:ℤ) := by rw [hu',hv']; push_cast; ring
  have hc : ((a:ℝ)/d-(b:ℝ)/e-(z+k-l:ℤ)) ≠ 0 := hshift ▸ ht
  have hden : (d : ℝ)*e ≤ L^4 := by
    rw [show L^4 = L^2 * L^2 by ring]
    exact mul_le_mul hd' he' (by positivity) (by positivity)
  rw [hshift]
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans
    (rational_grid_spacing a b (z+k-l) d e hd he hc)

/-- Equality of reduced rational frequency representatives modulo
integer shifts implies the exact integral congruence used to control
the raw compound-frequency multiplicity. -/
theorem normalized_rational_eq_num_congruence (a b d e : ℕ) (k l : ℤ)
    (hd : 0 < d) (he : 0 < e)
    (h : (a : ℝ)/d-k = (b : ℝ)/e-l) :
    a*e ≡ b*d [MOD d*e] := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he' : (0:ℝ) < e := by exact_mod_cast he
  apply Nat.modEq_iff_dvd.mpr
  use l-k
  have h' : (b:ℝ)*d-(a:ℝ)*e = (d:ℝ)*e*(l-k:ℤ) := by
    push_cast
    field_simp at h
    linarith
  exact_mod_cast h'

#print axioms normalized_rational_spacing
#print axioms normalized_rational_eq_num_congruence
end QuantitativePratt
