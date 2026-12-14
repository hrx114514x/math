import Suite.PrattV14SieveMajorant

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

/-- The original coefficients c_r: each actual squarefree upper-sieve
    choice contributes its sign divided by its denominator exactly once
    to every divisor of that denominator. -/
def sieveConductorCoefficient {I : Type*} [Fintype I] [DecidableEq I]
    {B : I→Finset ℕ} {K : I→ℕ} (r : ℕ) : ℂ :=
  ∑ u : UpperSieveChoices B K,
    if r∣upperSieveDenominator u then (upperSieveSign u:ℂ)/(upperSieveDenominator u:ℂ) else 0

theorem sieveConductorCoefficient_regroup {I : Type*} [Fintype I] [DecidableEq I]
    {B : I→Finset ℕ} {K : I→ℕ} (R : Finset ℕ) (F : ℕ→ℂ) :
    (∑ u : UpperSieveChoices B K,
      ((upperSieveSign u:ℂ)/(upperSieveDenominator u:ℂ)) *
        ∑ r∈R.filter (fun r=>r∣upperSieveDenominator u), F r) =
    ∑ r∈R, sieveConductorCoefficient (B:=B) (K:=K) r * F r := by
  classical
  simp_rw [sieveConductorCoefficient,Finset.sum_filter,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro u _
  split <;> simp_all

theorem sieveConductorCoefficient_norm {I : Type*} [Fintype I] [DecidableEq I]
    {B : I→Finset ℕ} {K : I→ℕ} (hP : ∀ i p,p∈B i→p.Prime) (r : ℕ) :
    ‖sieveConductorCoefficient (B:=B) (K:=K) r‖ ≤
    ∑ u : UpperSieveChoices B K,
      if r∣upperSieveDenominator u then (upperSieveDenominator u:ℝ)⁻¹ else 0 := by
  classical
  unfold sieveConductorCoefficient
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro u _
  by_cases h : r∣upperSieveDenominator u
  · rw [if_pos h,if_pos h,norm_div,Complex.norm_natCast,Complex.norm_intCast]
    have hh : |(upperSieveSign u:ℝ)| = 1 := by exact_mod_cast upperSieveSign_abs u
    rw [hh]
    simp [one_div]
  · simp [h]

#print axioms sieveConductorCoefficient_regroup
#print axioms sieveConductorCoefficient_norm
end
end Pratt
