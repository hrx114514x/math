import Suite.FKSSamplingDyadicBitCap

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

theorem rational_positive_half_pow (z : ℚ) (hz : 0<z) :
    (1/2:ℚ)^(z.den.log2+1)≤z := by
  have hD := z.den_pos
  have hPow : z.den<2^(z.den.log2+1) := (Nat.log2_lt hD.ne').mp (by omega)
  have hPow' : (z.den:ℚ)<2^(z.den.log2+1) := by exact_mod_cast hPow
  have hd : (0:ℚ)<z.den := by exact_mod_cast hD
  have hNum : 0<z.num := by
    have H : (0:ℚ)<(z.num:ℚ) := by
      have HH := (lt_div_iff₀ hd).mp (show 0<(z.num:ℚ)/(z.den:ℚ) by rwa [Rat.num_div_den])
      linarith only [HH]
    exact_mod_cast H
  have hn : (1:ℚ)≤z.num := by exact_mod_cast (show 1≤z.num by omega)
  rw [one_div_pow]
  calc
    _ ≤ (1:ℚ)/(z.den:ℚ) := div_le_div_of_nonneg_left one_pos.le hd hPow'.le
    _ ≤ (z.num:ℚ)/(z.den:ℚ) := div_le_div_of_nonneg_right hn hd.le
    _ = z := Rat.num_div_den z

/-- A computable constant and exponent are extracted from the
denominator of the literal progress scale, not a choice of a
sufficiently large asymptotic witness. -/
def samplingExplicitBitCap (n : ℕ) : ℕ :=
  (samplingProgressScaleRat^2/32).den.log2+1+
    (2*samplingProgressExponent+2)*(n.log2+1)

theorem sampling_explicit_bit_cap_correct (n : ℕ) (hn : 2≤n) :
      (1/2:ℚ)^(samplingExplicitBitCap n)
        ≤ samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)) := by
  let σ := samplingProgressScaleRat
  let h := samplingProgressExponent
  have hσ : 0<σ := sampling_progress_scale_rat_pos
  let z := σ^2/32
  let C := z.den.log2+1
  have hC : (1/2:ℚ)^C≤z := rational_positive_half_pow z (by unfold z; positivity)
  unfold samplingExplicitBitCap
  change (1/2:ℚ)^(C+(2*samplingProgressExponent+2)*(n.log2+1))≤_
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
  exact mul_le_mul hC (pow_le_pow_left₀ (pow_nonneg (by norm_num) _) hOne _) (by positivity) (by positivity)

#print axioms sampling_explicit_bit_cap_correct
end FKS
