import Suite.FKSSamplingActualDyadicStep
import Mathlib.Algebra.Order.Floor.Semiring

namespace FKS
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
noncomputable section

theorem sampling_add_one_le_two_power (k : ℕ) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

theorem sampling_dyadic_step_halvings_fuel (b : ℚ) (h₀ : 0<b) (h₁ : b ≤ 1) :
    let B := ⌈1/b⌉₊
    ∃ j ≤ B,b/2 ≤ (1/2:ℚ)^j ∧ (1/2:ℚ)^j ≤ b := by
  intro B
  have HB : 1/b ≤ (B:ℚ) := Nat.le_ceil _
  have HP : (B:ℚ)+1 ≤ (2:ℚ)^B := by exact_mod_cast sampling_add_one_le_two_power B
  have H : 1/b ≤ (2:ℚ)^B := HB.trans ((le_add_of_nonneg_right zero_le_one).trans HP)
  have hB : (1/2:ℚ)^B ≤ b := by
    calc
      _ = ((2:ℚ)^B)⁻¹ := by rw [one_div,inv_pow]
      _  ≤  (1/b)⁻¹ := (inv_le_inv₀ (pow_pos (by norm_num : (0:ℚ)<2) _) (one_div_pos.mpr h₀)).mpr H
      _ = _ := by rw [one_div,inv_inv]
  exact LeanSuite.SamplingThinning.dyadic_bracket_bounded h₁ B hB

variable {E : Type*}

theorem sampling_step_exponent_sum_le_length_mul (steps : List (Finset E×ℕ)) (B : ℕ)
    (hB : ∀ p∈steps,p.2 ≤ B) : (steps.map Prod.snd).sum ≤ steps.length*B := by
  induction steps with
  | nil => simp
  | cons p s ih =>
    have Hp := hB p List.mem_cons_self
    have Hs := ih (fun q hq=>hB q (List.mem_cons_of_mem p hq))
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      using Nat.add_le_add Hp Hs

/-- Uniform exponent and support accounting for an actual finite
dyadic run, prior to final exact rational thinning. -/
theorem sampling_finite_mass_exponent_bound (steps : List (Finset E×ℕ)) (B N : ℕ)
    (hSteps : steps.length ≤ N) (hB : ∀ p∈steps,p.2 ≤ B)
    (L : List (SamplingAtom E)) (hL : ∀ p∈L,LeanSuite.SamplingThinning.dyadic 0 p.1) :
    let R := LeanSuite.SamplingThinning.seriesLaw L steps
    R.length ≤ L.length+N ∧ ∀ p∈R,∃ k ≤ N*B,LeanSuite.SamplingThinning.dyadic k p.1 := by
  intro R
  have H := LeanSuite.SamplingThinning.seriesLaw_size_and_dyadic L 0 hL steps
  refine ⟨H.1.trans_le (Nat.add_le_add_left hSteps _),?_⟩
  intro p hp
  exact ⟨_,(sampling_step_exponent_sum_le_length_mul steps B hB).trans
    (Nat.mul_le_mul_right B hSteps),by simpa only [zero_add] using H.2 p hp⟩

#print axioms sampling_dyadic_step_halvings_fuel
#print axioms sampling_finite_mass_exponent_bound
end
end FKS
