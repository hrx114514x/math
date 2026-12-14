import Suite.FKSSamplingActualBitLaw

namespace FKS
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
noncomputable section

/-- Simultaneous polynomial fuel and pre/post-thinning denominator
budgets for the one reduced nonadaptive sampling instance. -/
theorem sampling_reduced_step_and_bit_budget :
    ∃ (K : ℕ) (A : ℝ),0<A ∧ ∀ n : ℕ, 2≤n → ∃ N B : ℕ,
      (N:ℝ)≤A*(n:ℝ)^K ∧ ((B*N:ℕ):ℝ)≤A*(n:ℝ)^(K+1) ∧
      (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)) ∧
      Real.log (16*(n:ℝ)/(samplingGammaRat n:ℝ)^2)≤
        (N:ℝ)*((samplingKappaRat n:ℝ)^2/(2*(n:ℝ)^2)) := by
  obtain ⟨K,C,hC,hN⟩ := sampling_iteration_fuel_polynomial
  obtain ⟨c,hB⟩ := sampling_actual_dyadic_exponent_cap
  let M := 2*samplingProgressExponent+2
  let k : ℝ := ((c+2*M+1:ℕ):ℝ)
  have hk : 1≤k := by
    unfold k
    exact_mod_cast (show 1≤c+2*M+1 by omega)
  let A := k*C
  have hA : 0<A := mul_pos (zero_lt_one.trans_le hk) hC
  refine ⟨K,A,hA,?_⟩
  intro n hn
  let B := c+M*(n.log2+1)
  obtain ⟨N,hNmax,hExp⟩ := hN n hn
  have hBmax : B≤(c+2*M+1)*n := by
    have H₁ : n.log2+1≤2*n := by have := Nat.log2_le_self n; omega
    have H₂ := Nat.mul_le_mul_left M H₁
    have H₃ : c≤c*n := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left c (show 1≤n by omega)
    unfold B
    nlinarith only [H₂,H₃]
  have hCast : (B:ℝ)≤k*(n:ℝ) := by
    unfold k
    exact_mod_cast hBmax
  have hN' : (N:ℝ)≤A*(n:ℝ)^K := hNmax.trans (by
    have H := mul_le_mul_of_nonneg_right hk (show 0≤C*(n:ℝ)^K by positivity)
    unfold A
    nlinarith only [H])
  refine ⟨N,B,hN',?_,hB n hn,hExp⟩
  push_cast
  calc
    _ ≤ (k*(n:ℝ))*(C*(n:ℝ)^K) := mul_le_mul hCast hNmax (by positivity) (by positivity)
    _ = _ := by unfold A; rw [pow_succ]; ring

#print axioms sampling_reduced_step_and_bit_budget
end
end FKS
