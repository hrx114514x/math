import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic

open scoped BigOperators
namespace Pratt
noncomputable section

private theorem dyadExponent (i : ℕ) (x : ℝ) :
    ((2:ℝ)^i)^x=((2:ℝ)^x)^i := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤2), mul_comm]

/-- Converts the cited uniform chain count to the tilted path weight
    on a dyad. The external FKL chain count is an explicit input. -/
theorem pratt_fkl_dyad_weight {X : Type*} (P : Finset X) (ratio : X → ℝ) (len : X → ℕ)
    (η C : ℝ) (i : ℕ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hDouble : ∀ x ∈ P, (2:ℝ)^(len x)≤ratio x)
    (hDyad : ∀ x ∈ P, (2:ℝ)^i≤ratio x)
    (hCount : (P.card : ℝ)≤C*((2:ℝ)^(i+1))^(1+η)) :
    ∑ x ∈ P, ((2:ℝ)^η)^(len x)/ratio x ≤
      C*(2:ℝ)^(1+η)*((2:ℝ)^(2*η))^i := by
  have hi : 0 < (2:ℝ)^i := by positivity
  have H : ∀ x ∈ P, ((2:ℝ)^η)^(len x)/ratio x ≤ ((2:ℝ)^i)^(η-1) := by
    intro x hx
    have hr := lt_of_lt_of_le hi (hDyad x hx)
    rw [← dyadExponent]
    calc
      (2 ^ len x) ^ η / ratio x ≤ (ratio x)^η/ratio x :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) (hDouble x hx) hη) hr.le
      _ = (ratio x)^(η-1) := by rw [Real.rpow_sub hr, Real.rpow_one]
      _ ≤ ((2:ℝ)^i)^(η-1) :=
        Real.rpow_le_rpow_of_nonpos hi (hDyad x hx) (sub_nonpos.mpr hη')
  calc
    ∑ x ∈ P, ((2:ℝ)^η)^(len x)/ratio x ≤
        ∑ _x ∈ P, ((2:ℝ)^i)^(η-1) := Finset.sum_le_sum H
    _ = (P.card:ℝ)*((2:ℝ)^i)^(η-1) := by simp
    _ ≤ (C*((2:ℝ)^(i+1))^(1+η))*((2:ℝ)^i)^(η-1) :=
      mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = _ := by
      rw [pow_succ, Real.mul_rpow hi.le (by norm_num)]
      calc
        _ = C*2^(1+η)*(((2:ℝ)^i)^(1+η)*((2:ℝ)^i)^(η-1)) := by ring
        _ = _ := by rw [← Real.rpow_add hi, show (1+η)+(η-1)=2*η by ring, dyadExponent]

/-- Total weighted path mass under a dyad-indexed FKL count, without adding
    an extra factor equal to the number of dyads. -/
theorem pratt_fkl_first_frontier_weight {X : Type*} (P : ℕ → Finset X)
    (ratio : X → ℝ) (len : X → ℕ) (η C : ℝ) (N : ℕ) (hη : 0 < η) (hη' : η ≤ 1)
    (hC : 0 ≤ C)
    (hDouble : ∀ i < N, ∀ x ∈ P i, (2:ℝ)^(len x)≤ratio x)
    (hDyad : ∀ i < N, ∀ x ∈ P i, (2:ℝ)^i≤ratio x)
    (hCount : ∀ i < N, ((P i).card : ℝ)≤C*((2:ℝ)^(i+1))^(1+η)) :
    ∑ i ∈ Finset.range N, ∑ x ∈ P i, ((2:ℝ)^η)^(len x)/ratio x ≤
      (C*(2:ℝ)^(1+η)/((2:ℝ)^(2*η)-1))*((2:ℝ)^N)^(2*η) := by
  let b := (2:ℝ)^(2*η)
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by positivity)
  have hgeom : ∑ i ∈ Finset.range N, b^i ≤ b^N/(b-1) := by
    rw [le_div_iff₀ (sub_pos.mpr hb), geom_sum_mul]
    linarith
  calc
    _ ≤ ∑ i ∈ Finset.range N, C*(2:ℝ)^(1+η)*b^i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact pratt_fkl_dyad_weight (P i) ratio len η C i hη.le hη'
        (hDouble i hi') (hDyad i hi') (hCount i hi')
    _ = (C*(2:ℝ)^(1+η))*(∑ i ∈ Finset.range N,b^i) := by rw [Finset.mul_sum]
    _ ≤ (C*(2:ℝ)^(1+η))*(b^N/(b-1)) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by rw [dyadExponent]; simp only [b]; ring

#print axioms pratt_fkl_first_frontier_weight
#print axioms pratt_fkl_dyad_weight
end
end Pratt
