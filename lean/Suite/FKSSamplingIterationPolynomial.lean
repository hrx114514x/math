import Suite.FKSSamplingRationalParameters
import Mathlib.Algebra.Order.Floor.Semiring

namespace FKS
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
noncomputable section

def samplingProgressExponent : ℕ := 11*(8*samplingD+1)

def samplingProgressScaleRat : ℚ :=
    (samplingSigmaRat/4)*(samplingPRat/(16000*(samplingD:ℚ)))^(8*samplingD+1)

theorem sampling_progress_scale_rat_pos : 0<samplingProgressScaleRat := by
  have HD : 0<samplingD := by norm_num [samplingD]
  have hD : (0:ℚ)<samplingD := by exact_mod_cast HD
  have hP : 0<samplingPRat := by unfold samplingPRat; positivity
  have hσ : 0<samplingSigmaRat := by norm_num [samplingSigmaRat]
  exact mul_pos (div_pos hσ (by norm_num)) (pow_pos (div_pos hP (by positivity)) _)

theorem sampling_lambda_exact_poly_scale (n : ℕ) (hn : 2 ≤ n) :
    samplingLambdaRat n*(n:ℚ)^samplingProgressExponent=samplingProgressScaleRat := by
  have hD : samplingD≠0 := by norm_num [samplingD]
  have hN : (n:ℚ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have H := LeanSuite.SamplingProgress.progress_parameter_exact samplingD samplingSigmaRat (n:ℚ) hD hN
  dsimp only at H
  unfold samplingLambdaRat samplingCutoffRat samplingProgressExponent samplingProgressScaleRat
  change (samplingRhoRat n*(samplingSigmaRat*samplingRhoRat n^(8*samplingD))/4)*
    (n:ℚ)^(11*(8*samplingD+1))=_
  rw [← mul_assoc]
  exact H

theorem sampling_gamma_kappa_exact_real_scale (n : ℕ) (hn : 2 ≤ n) :
    let c := (samplingProgressScaleRat:ℝ)
    (samplingGammaRat n:ℝ)*(n:ℝ)^(samplingProgressExponent+1)=c/8 ∧
    (samplingKappaRat n:ℝ)*(n:ℝ)^samplingProgressExponent=c/2 := by
  intro c
  have hn0 : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have H := sampling_lambda_exact_poly_scale n hn
  have HG : samplingGammaRat n*(n:ℚ)^(samplingProgressExponent+1)=samplingProgressScaleRat/8 := by
    unfold samplingGammaRat
    rw [pow_succ]
    calc
      _ = samplingLambdaRat n*(n:ℚ)^samplingProgressExponent/8 := by
        field_simp [ne_of_gt hn0] <;> ring
      _ = _ := by rw [H]
  have HK : samplingKappaRat n*(n:ℚ)^samplingProgressExponent=samplingProgressScaleRat/2 := by
    unfold samplingKappaRat
    calc
      _ = samplingLambdaRat n*(n:ℚ)^samplingProgressExponent/2 := by ring
      _ = _ := by rw [H]
  have HGR := congrArg (fun q : ℚ=> (q:ℝ)) HG
  have HKR := congrArg (fun q : ℚ=> (q:ℝ)) HK
  push_cast at HGR HKR
  exact ⟨HGR,HKR⟩

/-- An explicit polynomial in combinatorial size bounds the required
fuel of the actual nonadaptive sampler. The power is enormous, but
fixed independently of input and price bit lengths. -/
theorem sampling_iteration_fuel_polynomial :
    ∃ K : ℕ,∃ C : ℝ,0<C ∧ ∀ n : ℕ,2 ≤ n → ∃ N : ℕ,(N:ℝ) ≤ C*(n:ℝ)^K ∧
      Real.log (16*(n:ℝ)/(samplingGammaRat n:ℝ)^2) ≤ 
        (N:ℝ)*((samplingKappaRat n:ℝ)^2/(2*(n:ℝ)^2)) := by
  let k := samplingProgressExponent
  let z := (samplingProgressScaleRat:ℝ)
  let c₁ := z/8
  let c₂ := z/2
  have hz : 0<z := by
    change 0<(samplingProgressScaleRat:ℝ)
    exact_mod_cast sampling_progress_scale_rat_pos
  have h₁ : 0<c₁ := by dsimp [c₁]; positivity
  have h₂ : 0<c₂ := by dsimp [c₂]; positivity
  let C₀ := (32:ℝ)/(c₁^2*c₂^2)
  let K := (k+1)*2+k*2+3
  have hC₀ : 0<C₀ := by dsimp [C₀]; positivity
  refine ⟨K,C₀+1,by linarith only [hC₀],?_⟩
  intro n hn
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := by linarith only [hn₂]
  let Γ := (samplingGammaRat n:ℝ)
  let κ := (samplingKappaRat n:ℝ)
  let a := (16:ℝ)*n/Γ^2
  let r := κ^2/(2*(n:ℝ)^2)
  have hScale := sampling_gamma_kappa_exact_real_scale n hn
  have hΓ : Γ=c₁/(n:ℝ)^(k+1) :=
    (eq_div_iff (pow_pos hn₀ _).ne').mpr hScale.1
  have hκ : κ=c₂/(n:ℝ)^k :=
    (eq_div_iff (pow_pos hn₀ _).ne').mpr hScale.2
  have hΓ₀ : 0<Γ := hΓ.symm ▸ div_pos h₁ (pow_pos hn₀ _)
  have hκ₀ : 0<κ := hκ.symm ▸ div_pos h₂ (pow_pos hn₀ _)
  have ha : 0<a := by dsimp [a]; positivity
  have hr : 0<r := by dsimp [r]; positivity
  have hPow : (n:ℝ)^K=((n:ℝ)^(k+1))^2*((n:ℝ)^k)^2*(n:ℝ)^3 := by
    unfold K
    rw [pow_add,pow_add, pow_mul,pow_mul]
  have hX : a/r=C₀*(n:ℝ)^K := by
    unfold a r C₀
    rw [hΓ,hκ,hPow]
    field_simp [ne_of_gt h₁,ne_of_gt h₂,ne_of_gt hn₀] <;> ring
  let N := ⌈a/r⌉₊
  have hN : a/r ≤ (N:ℝ) := Nat.le_ceil _
  have hN' : (N:ℝ)<a/r+1 := Nat.ceil_lt_add_one (div_nonneg ha.le hr.le)
  have hPow₁ : (1:ℝ) ≤ (n:ℝ)^K := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ n by linarith only [hn₂]) K
  refine ⟨N,?_ ,?_⟩
  · rw [hX] at hN'
    linarith only [hN',hPow₁]
  · change Real.log a ≤ (N:ℝ)*r
    have H := (div_le_iff₀ hr).mp hN
    have H' := Real.log_le_sub_one_of_pos ha
    linarith only [H,H']

#print axioms sampling_lambda_exact_poly_scale
#print axioms sampling_iteration_fuel_polynomial
end
end FKS
