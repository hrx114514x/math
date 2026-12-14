import Suite.FKSSamplingPriceIntegratedLower
import Suite.SamplingPriceConstants

namespace FKS
noncomputable section
set_option maxHeartbeats 1200000

def samplingSigma : ℝ := 1/10^18
def samplingK : ℝ := 10^32
def samplingD : ℕ := 10^32+2*10^18+4
def samplingP : ℝ := 1/(8*(samplingD:ℝ))
def samplingRho (n : ℕ) : ℝ := samplingP*samplingEps n/(16*(samplingD:ℝ)*n^3)
def samplingCutoff (n : ℕ) : ℝ := (samplingRho n)^(8*samplingD)
def samplingXi (n : ℕ) : ℝ := samplingSigma*samplingCutoff n
def samplingLambda (n : ℕ) : ℝ := samplingRho n*samplingXi n/4

theorem samplingSigma_bounds : 0<samplingSigma ∧ samplingSigma≤1/1000 := by
  norm_num [samplingSigma]
theorem samplingK_nonneg : 0≤samplingK := by
  norm_num [samplingK]
theorem samplingD_exact : (samplingD:ℝ)=samplingK+2/samplingSigma+4 := by
  norm_num [samplingD,samplingK,samplingSigma]
theorem samplingD_ge_one : (1:ℝ)≤samplingD := by
  norm_num [samplingD]
theorem samplingP_bounds : 0<samplingP ∧ samplingP≤1/2 := by
  unfold samplingP
  have h : 0<8*(samplingD:ℝ) := by linarith only [samplingD_ge_one]
  exact ⟨one_div_pos.mpr h,(div_le_iff₀ h).mpr (by linarith only [samplingD_ge_one])⟩
theorem samplingP_mul_D : samplingP*(samplingD:ℝ)=1/8 := by
  unfold samplingP
  have h : (samplingD:ℝ)≠0 := by linarith only [samplingD_ge_one]
  field_simp <;> ring
theorem samplingRho_exact (n : ℕ) (hn : 2≤n) :
    16*(samplingD:ℝ)*(n:ℝ)^3*samplingRho n=samplingP*samplingEps n := by
  have h : (samplingD:ℝ)≠0 := by linarith only [samplingD_ge_one]
  have H : (2:ℝ)≤n := by exact_mod_cast hn
  have hn' : (n:ℝ)≠0 := by linarith only [H]
  unfold samplingRho
  field_simp <;> ring

theorem samplingRho_bounds (n : ℕ) (hn : 2≤n) :
    0<samplingRho n ∧ samplingRho n≤1/(4*(n:ℝ)) := by
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  have hN1 : 1≤(n:ℝ) := by linarith only [hN]
  have hN0 : 0<(n:ℝ) := by linarith only [hN]
  have hD0 : 0<(samplingD:ℝ) := by linarith only [samplingD_ge_one]
  have hd := mul_pos (mul_pos (by norm_num : (0:ℝ)<16) hD0) (pow_pos hN0 3)
  have hε := samplingEps_small n hn
  have hP := samplingP_bounds
  unfold samplingRho
  constructor
  · exact div_pos (mul_pos hP.1 hε.1) hd
  · apply (div_le_div_iff₀ hd (by positivity)).mpr
    have h₁ : samplingP*samplingEps n≤1 :=
      (mul_le_mul hP.2 hε.2 hε.1.le (by norm_num)).trans (by norm_num)
    have h₂ : (n:ℝ)≤(n:ℝ)^3 := by
      have h₀ : 1≤(n:ℝ)^2 := by simpa using pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hN1 2
      nlinarith only [mul_le_mul_of_nonneg_left h₀ hN0.le]
    calc
      _ ≤ 1*(4*(n:ℝ)) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ ≤ 16*1*(n:ℝ)^3 := by linarith only [h₂,hN0]
      _ ≤ 16*(samplingD:ℝ)*(n:ℝ)^3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left samplingD_ge_one (by norm_num)) (pow_nonneg hN0.le _)
      _ = _ := by rw [one_mul]

theorem samplingWindow_bounds (n : ℕ) (hn : 2≤n) :
    0<samplingCutoff n ∧ samplingCutoff n≤1/(4*(n:ℝ)) ∧ samplingCutoff n≤1 := by
  have HR := samplingRho_bounds n hn
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  have hB : (1:ℝ)/(4*n)≤1 := (div_le_iff₀ (by linarith only [hN])).mpr (by linarith only [hN])
  have hre : 1≤8*samplingD := by norm_num [samplingD]
  have hPow : samplingCutoff n≤samplingRho n := by
    unfold samplingCutoff
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 8*samplingD≠0)
    rw [hk,pow_succ]
    exact mul_le_of_le_one_left HR.1.le (pow_le_one₀ HR.1.le (HR.2.trans hB))
  exact ⟨pow_pos HR.1 _, hPow.trans HR.2, hPow.trans (HR.2.trans hB)⟩

theorem samplingCutoff_pow (n : ℕ) (hn : 2≤n) :
    (samplingCutoff n)^samplingP=samplingRho n := by
  have hN : (0:ℝ)≤samplingRho n := (samplingRho_bounds n hn).1.le
  have hC : (8:ℝ)*(samplingD:ℝ)≠0 := by linarith only [samplingD_ge_one]
  have hE : ((8*samplingD:ℕ):ℝ)*samplingP=1 := by
    push_cast
    unfold samplingP
    field_simp
  unfold samplingCutoff
  rw [← Real.rpow_natCast,←Real.rpow_mul hN,hE,Real.rpow_one]

theorem samplingXi_bounds (n : ℕ) (hn : 2≤n) :
    0<samplingXi n ∧ samplingXi n≤samplingCutoff n :=
  ⟨mul_pos samplingSigma_bounds.1 (samplingWindow_bounds n hn).1,
    mul_le_of_le_one_left (samplingWindow_bounds n hn).1.le
      (samplingSigma_bounds.2.trans (by norm_num))⟩

theorem samplingLambda_bounds (n : ℕ) (hn : 2≤n) :
    0<samplingLambda n ∧ samplingLambda n≤samplingXi n/2 ∧
    2*samplingLambda n/samplingXi n≤samplingRho n := by
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  have hB : (1:ℝ)/(4*n)≤1 := (div_le_iff₀ (by linarith only [hN])).mpr (by linarith only [hN])
  have HR := samplingRho_bounds n hn
  have HX := samplingXi_bounds n hn
  unfold samplingLambda
  refine ⟨div_pos (mul_pos HR.1 HX.1) (by norm_num),?_,?_⟩
  · have H := mul_le_mul_of_nonneg_right (HR.2.trans hB) HX.1.le
    linarith only [H,HX.1]
  · apply (div_le_iff₀ HX.1).mpr
    nlinarith only [mul_nonneg HR.1.le HX.1.le]

#print axioms samplingRho_bounds
#print axioms samplingCutoff_pow
#print axioms samplingLambda_bounds
end
end FKS
