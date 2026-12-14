import Suite.FKSSamplingIterationPolynomial
import Suite.SamplingDyadic

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false
noncomputable section

/-- The exponent cutoff of the actual nonadaptive dyadic line search
is logarithmic, with input-independent constants even for the
manuscript's very small progress scale. -/
theorem sampling_actual_dyadic_exponent_cap :
    ∃ C : ℕ, ∀ n : ℕ,2≤n →
      (1/2:ℚ)^(C+(2*samplingProgressExponent+2)*(n.log2+1))
        ≤ samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)) := by
  let σ := samplingProgressScaleRat
  let h := samplingProgressExponent
  have hσ : 0<σ := sampling_progress_scale_rat_pos
  obtain ⟨C,hC⟩ := exists_pow_lt_of_lt_one (show 0<σ^2/32 by positivity)
    (show (1/2:ℚ)<1 by norm_num)
  refine ⟨C,?_⟩
  intro n hn
  have hn' : n≠0 := by omega
  have hnQ : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have hn2 : n<2^(n.log2+1) := (Nat.log2_lt hn').mp (by omega)
  have hnR : (n:ℚ)<2^(n.log2+1) := by exact_mod_cast hn2
  have hOne : (1/2:ℚ)^(n.log2+1)≤1/(n:ℚ) := by
    rw [one_div_pow]
    exact div_le_div_of_nonneg_left one_pos.le hnQ hnR.le
  have hLam : samplingLambdaRat n=σ/(n:ℚ)^h :=
    (eq_div_iff (pow_pos hnQ _).ne').mpr (sampling_lambda_exact_poly_scale n hn)
  have hStep : samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ))=
      σ^2/32*(1/(n:ℚ))^(2*h+2) := by
    unfold samplingKappaRat samplingGammaRat
    rw [hLam,pow_add,pow_mul,one_div_pow,one_div_pow,← pow_mul,Nat.mul_comm 2 h,pow_mul]
    field_simp [hnQ.ne'] <;> ring
  rw [pow_add,Nat.mul_comm (2*samplingProgressExponent+2),pow_mul,hStep]
  exact mul_le_mul hC.le (pow_le_pow_left₀ (pow_nonneg (by norm_num) _) hOne _) (by positivity) (by positivity)

/-- The least acceptable dyadic update exponent is automatically
bounded by the combinatorial logarithmic cutoff, in every nonfinal
state (whose deficit exceeds one half the prescribed slack). -/
theorem sampling_bounded_actual_dyadic_bracket :
    ∃ C : ℕ,∀ (n : ℕ) (D : ℚ),2≤n→samplingGammaRat n/2≤D→
      samplingKappaRat n*D/(n:ℚ)≤1→
      ∃ i≤C+(2*samplingProgressExponent+2)*(n.log2+1),
        (samplingKappaRat n*D/(n:ℚ))/2≤(1/2:ℚ)^i ∧
        (1/2:ℚ)^i≤samplingKappaRat n*D/(n:ℚ) := by
  obtain ⟨C,hC⟩ := sampling_actual_dyadic_exponent_cap
  refine ⟨C,?_⟩
  intro n D hn hD hB
  apply LeanSuite.SamplingThinning.dyadic_bracket_bounded hB
  have hκ := (sampling_rational_update_parameter_bounds n hn).2.1.1.le
  have hN : 0≤(n:ℚ) := by positivity
  have hMono := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD hκ) hN
  have he : samplingKappaRat n*(samplingGammaRat n/2)/(n:ℚ)=
      samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)) := by ring
  rw [he] at hMono
  exact (hC n hn).trans hMono

#print axioms sampling_actual_dyadic_exponent_cap
#print axioms sampling_bounded_actual_dyadic_bracket
end
end FKS
