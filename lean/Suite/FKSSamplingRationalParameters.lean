import Suite.FKSSamplingProgressParameters

namespace FKS
set_option maxHeartbeats 1000000

def samplingSigmaRat : ℚ := 1/10^18
def samplingPRat : ℚ := 1/(8*(samplingD:ℚ))
def samplingEpsRat (n : ℕ) : ℚ := 1/(1000*(n:ℚ)^8)
def samplingRhoRat (n : ℕ) : ℚ := samplingPRat*samplingEpsRat n/(16*(samplingD:ℚ)*(n:ℚ)^3)
def samplingCutoffRat (n : ℕ) : ℚ := (samplingRhoRat n)^(8*samplingD)
def samplingLambdaRat (n : ℕ) : ℚ := samplingRhoRat n*(samplingSigmaRat*samplingCutoffRat n)/4
def samplingGammaRat (n : ℕ) : ℚ := samplingLambdaRat n/(8*n)
def samplingKappaRat (n : ℕ) : ℚ := samplingLambdaRat n/2

theorem sampling_lambda_rational_cast (n : ℕ) : (samplingLambdaRat n:ℝ)=samplingLambda n := by
  unfold samplingLambdaRat samplingSigmaRat samplingCutoffRat samplingRhoRat samplingPRat samplingEpsRat
    samplingLambda samplingXi samplingCutoff samplingRho samplingP samplingEps samplingSigma
  push_cast
  rfl

theorem sampling_rational_update_parameter_bounds (n : ℕ) (hn : 2≤n) :
    (0<samplingGammaRat n ∧ samplingGammaRat n≤1) ∧
    (0<samplingKappaRat n ∧ samplingKappaRat n≤1/4) ∧
    (n:ℝ)*(samplingGammaRat n:ℝ)≤samplingLambda n/2 ∧
    (samplingKappaRat n:ℝ)=samplingLambda n/2 := by
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hnP : 0<(n:ℝ) := by linarith only [hnR]
  have hLam := samplingLambda_bounds n hn
  have hXi := samplingXi_bounds n hn
  have hU := (samplingWindow_bounds n hn).2.2
  have hLen : samplingLambda n≤1/2 := by linarith only [hLam.2.1,hXi.2,hU]
  have hΓ : (samplingGammaRat n:ℝ)=samplingLambda n/(8*n) := by
    unfold samplingGammaRat
    push_cast
    rw [sampling_lambda_rational_cast]
  have hK : (samplingKappaRat n:ℝ)=samplingLambda n/2 := by
    unfold samplingKappaRat
    push_cast
    rw [sampling_lambda_rational_cast]
  have hG0 : 0<(samplingGammaRat n:ℝ) := by rw [hΓ]; exact div_pos hLam.1 (by positivity)
  have hG1 : (samplingGammaRat n:ℝ)≤1 := by
    rw [hΓ]
    exact (div_le_one (by positivity)).mpr (by linarith only [hnR,hLen])
  have hK0 : 0<(samplingKappaRat n:ℝ) := by rw [hK]; exact div_pos hLam.1 (by norm_num)
  have hK1 : (samplingKappaRat n:ℝ)≤1/4 := by rw [hK]; linarith only [hLen]
  have hK1' : (samplingKappaRat n:ℝ)≤((1/4:ℚ):ℝ) := by push_cast; exact hK1
  refine ⟨⟨by exact_mod_cast hG0,by exact_mod_cast hG1⟩,⟨by exact_mod_cast hK0,by exact_mod_cast hK1'⟩,?_,hK⟩
  rw [hΓ,show (n:ℝ)*(samplingLambda n/(8*n))=samplingLambda n/8 by field_simp [hnP.ne'] <;> ring]
  linarith only [hLam.1]

#print axioms sampling_lambda_rational_cast
#print axioms sampling_rational_update_parameter_bounds
end FKS
