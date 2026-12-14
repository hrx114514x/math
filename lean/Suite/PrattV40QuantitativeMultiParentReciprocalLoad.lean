import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

/-- Actual reciprocal test load for at least half the groups and at
least a third of each group's primes. The only prime-counting inputs
are the two uniform interval cardinality estimates. -/
theorem multi_retained_parent_reciprocal_load {I α : Type*} (G : Finset I)
    (S : I → Finset α) (pval : α → ℝ) (N : I → ℕ) (scale : I → ℝ) (k J : ℕ) (v : ℝ)
    (hv : 0 < v) (hk : k ≤ 2*G.card) (hK : G.card ≤ k)
    (hClockLo : v/2 ≤ (J:ℝ)*k) (hClockHi : (J:ℝ)*k ≤ 3*v)
    (hs : ∀ i ∈ G, 0 < scale i ∧ scale i ≤ 3*v*(N i) ∧ (N i:ℝ)*v ≤ 2*scale i)
    (hS : ∀ i ∈ G, N i ≤ 3*(S i).card ∧ (S i).card ≤ N i)
    (hp : ∀ i ∈ G, ∀ p ∈ S i, scale i ≤ pval p ∧ pval p ≤ 2*scale i) :
    let U := (J:ℝ) * ∑ i ∈ G, ∑ p ∈ S i, (1:ℝ)/pval p
    1/96 ≤ U ∧ U ≤ 6 := by
  intro U
  have hlow (i : I) (hi : i ∈ G) : 1/(18*v) ≤ ∑ p ∈ S i, (1:ℝ)/pval p := by
    obtain ⟨ha,hb,_⟩ := hs i hi
    have hca : (N i:ℝ) ≤ 3*((S i).card:ℝ) := by exact_mod_cast (hS i hi).1
    have hc : scale i ≤ 3*v*(3*((S i).card:ℝ)) :=
      hb.trans (mul_le_mul_of_nonneg_left hca (by positivity))
    have hd : 1/(18*v) ≤ ((S i).card:ℝ)/(2*scale i) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    calc
      _ ≤ ((S i).card:ℝ)/(2*scale i) := hd
      _ = ∑ _p ∈ S i, (1:ℝ)/(2*scale i) := by simp [nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ _ := Finset.sum_le_sum (fun p hp' =>
        one_div_le_one_div_of_le (ha.trans_le (hp i hi p hp').1) (hp i hi p hp').2)
  have hhigh (i : I) (hi : i ∈ G) : (∑ p ∈ S i, (1:ℝ)/pval p) ≤ 2/v := by
    obtain ⟨ha,_,hb⟩ := hs i hi
    have hca : ((S i).card:ℝ) ≤ N i := by exact_mod_cast (hS i hi).2
    calc
      _ ≤ ∑ _p ∈ S i, (1:ℝ)/(scale i) :=
        Finset.sum_le_sum (fun p hp' => one_div_le_one_div_of_le ha (hp i hi p hp').1)
      _ = ((S i).card:ℝ)/(scale i) := by simp [nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ (N i:ℝ)/(scale i) := div_le_div_of_nonneg_right hca ha.le
      _ ≤ _ := (div_le_div_iff₀ ha hv).2 hb
  have HLo : (G.card:ℝ)/(18*v) ≤ ∑ i ∈ G, ∑ p ∈ S i, (1:ℝ)/pval p := by
    simpa [nsmul_eq_mul,div_eq_mul_inv] using Finset.sum_le_sum hlow
  have HHi : (∑ i ∈ G, ∑ p ∈ S i, (1:ℝ)/pval p) ≤ 2*(G.card:ℝ)/v := by
    have h := Finset.sum_le_sum hhigh
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    convert h using 1 <;> ring
  have hk' : (k:ℝ) ≤ 2*(G.card:ℝ) := by exact_mod_cast hk
  have hK' : (G.card:ℝ) ≤ k := by exact_mod_cast hK
  constructor
  · have hb := mul_le_mul_of_nonneg_left hk' (show (0:ℝ) ≤ J by positivity)
    have hh := hClockLo.trans hb
    calc
      _ ≤ (J:ℝ)*(G.card:ℝ)/(18*v) := by
        apply (le_div_iff₀ (by positivity : 0 < 18*v)).mpr
        linarith
      _ = (J:ℝ)*((G.card:ℝ)/(18*v)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left HLo (by positivity)
  · have hb := (mul_le_mul_of_nonneg_left hK' (show (0:ℝ) ≤ J by positivity)).trans hClockHi
    calc
      _ ≤ (J:ℝ)*(2*(G.card:ℝ)/v) := mul_le_mul_of_nonneg_left HHi (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hv).mpr
        linarith

#print axioms multi_retained_parent_reciprocal_load
end
end QuantitativePratt
