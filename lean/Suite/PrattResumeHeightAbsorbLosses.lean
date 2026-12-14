import Suite.PrattResumeHeightNumericParameters

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

/-- Exact indicator-free numeric book-keeping. The powers in the published
proof are slightly better; bounding sqrt(L) by L still gives every D. -/
theorem pratt_two_endpoint_masses_absorb (σ : ℕ) (L D T c C t K : ℝ)
    (J : ℕ) (hL : 1≤L) (hT : T=Real.log L) (hD : 0<D) (hK : 0≤K)
    (ht : 1≤t) (hJ : C*T≤J)
    (hσ₁ : D+σ+3≤c*C/4) (hσ₂ : D+σ+3≤C*Real.log t) :
    (L^σ)*((1+2*L^(1/2:ℝ)*(1+L))*(K*L*Real.exp (-(c*C/4)*T))+
      (2*L^(1/2:ℝ)*(1+L))/t^J)≤ (5*K+4)/L^D := by
  have hLp : 0<L := by linarith
  have hTn : 0≤T := by rw [hT]; exact Real.log_nonneg hL
  let a : ℝ := D+σ+3
  have hPow : 0<L^a := Real.rpow_pos_of_pos hLp _
  have hF : Real.exp (-(c*C/4)*T)≤(L^a)⁻¹ := by
    rw [←Real.rpow_neg hLp.le,Real.rpow_def_of_pos hLp,←hT]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right hσ₁ hTn
    dsimp [a]
    nlinarith only [H]
  have hG : L^a≤t^J := by
    rw [Real.rpow_def_of_pos hLp,←hT]
    apply le_trans _ (pratt_long_good_exponent_numeric C T t J ht hJ)
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right hσ₂ hTn
    dsimp [a]
    nlinarith only [H]
  have hSQ : L^(1/2:ℝ)≤L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/2:ℝ)≤1)
  have hLsum : 1+L≤2*L := by linarith
  have hB : 2*L^(1/2:ℝ)*(1+L)≤4*L^2 := by
    calc
      _ ≤ 2*L*(2*L) := mul_le_mul (by linarith only [hSQ]) hLsum (by positivity) (by positivity)
      _ = _ := by ring
  have hA : 1+2*L^(1/2:ℝ)*(1+L)≤5*L^2 := by
    nlinarith [mul_le_mul hL hL (by norm_num : (0:ℝ)≤1) hLp.le]
  have hE₁ : (1+2*L^(1/2:ℝ)*(1+L))*(K*L*Real.exp (-(c*C/4)*T))≤
      (5*K*L^3)/L^a := by
    calc
      _ ≤ (5*L^2)*(K*L*(L^a)⁻¹) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left hF (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hE₂ : (2*L^(1/2:ℝ)*(1+L))/t^J ≤ (4*L^3)/L^a := by
    calc
      _ ≤ (4*L^2)/L^a :=
        (div_le_div_of_nonneg_right hB (by linarith only [hPow,hG])).trans
          (div_le_div_of_nonneg_left (by positivity) hPow hG)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hPow.le
        have H := mul_le_mul_of_nonneg_left hL (show 0≤4*L^2 by positivity)
        nlinarith only [H]
  calc
    _ ≤ (L^σ)*((5*K*L^3)/L^a+(4*L^3)/L^a) :=
      mul_le_mul_of_nonneg_left (add_le_add hE₁ hE₂) (by positivity)
    _ = _ := by
      have hLA : L^a=L^D*L^σ*L^3 := by
        dsimp [a]
        rw [Real.rpow_add hLp,Real.rpow_add hLp,Real.rpow_natCast]
        congr 1
        exact Real.rpow_natCast L 3
      rw [hLA]
      have hz : L^D≠0 := (Real.rpow_pos_of_pos hLp _).ne'
      have hz' : L≠0 := hLp.ne'
      field_simp
      <;> ring

/-- Choose one C for both terms; real exponents D are not rounded. -/
theorem pratt_source_choose_cutoff_constant (σ : ℕ) (D c t : ℝ)
    (hD : 0<D) (hc : 0<c) (ht : 1<t) :
    ∃ C : ℝ,1≤C ∧ D+σ+3≤c*C/4 ∧ D+σ+3≤C*Real.log t := by
  let a : ℝ := D+σ+3
  let C := max 1 (max (4*a/c) (a/Real.log t))
  have ht' := Real.log_pos ht
  refine ⟨C,le_max_left _ _,?_,?_⟩
  · have H : 4*a/c≤C := (le_max_left _ _).trans (le_max_right _ _)
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
      (by simpa only [a,mul_comm (D + (σ:ℝ) + 3) 4, mul_comm C c] using (div_le_iff₀ hc).mp H)
  · have H : a/Real.log t≤C := (le_max_right _ _).trans (le_max_right _ _)
    exact (div_le_iff₀ ht').mp H

#print axioms pratt_two_endpoint_masses_absorb
#print axioms pratt_source_choose_cutoff_constant
end
end Pratt
