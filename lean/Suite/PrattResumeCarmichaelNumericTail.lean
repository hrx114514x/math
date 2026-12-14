import Suite.PrattResumeHeightSourceRounding

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_two_cutoff_reciprocals (Y : ℕ) (hY : 2≤Y) :
    1/((Y:ℝ)-1)+1/(Y:ℝ)≤3/(Y:ℝ) := by
  have hy : (2:ℝ)≤Y := by exact_mod_cast hY
  have hy0 : 0<(Y:ℝ) := by linarith
  have hy1 : 0<(Y:ℝ)-1 := by linarith
  have H : 1/((Y:ℝ)-1)≤2/(Y:ℝ) := by
    apply (div_le_div_iff₀ hy1 hy0).mpr
    linarith
  linarith only [H,show 3/(Y:ℝ)=2/(Y:ℝ)+1/(Y:ℝ) by ring]

theorem pratt_source_power_tail_numeric (σ Y : ℕ) (L T C D : ℝ)
    (hY : 2≤Y) (hL : 1≤L) (hT : T=Real.log L) (hD : 0<D)
    (hCL : D+σ+3≤C*Real.log T)
    (hCut : Real.exp (C*T*Real.log T)≤Y) :
    (1+L^σ*(2*L^(1/2:ℝ)*(1+L)))*(1/((Y:ℝ)-1)+1/(Y:ℝ))≤15/L^D := by
  have hLp : 0<L := by linarith
  have hTn : 0≤T := by rw [hT]; exact Real.log_nonneg hL
  have hYp : 0<(Y:ℝ) := by exact_mod_cast (by omega : 0<Y)
  let a : ℝ := D+σ+3
  have hYa : L^a≤(Y:ℝ) := by
    rw [Real.rpow_def_of_pos hLp,←hT]
    apply le_trans _ hCut
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right hCL hTn
    dsimp [a]
    nlinarith only [H]
  have hPa : 0<L^a := Real.rpow_pos_of_pos hLp _
  have hInv : 1/((Y:ℝ)-1)+1/(Y:ℝ)≤3/L^a :=
    (pratt_two_cutoff_reciprocals Y hY).trans
      (div_le_div_of_nonneg_left (by positivity) hPa hYa)
  have hSQ : L^(1/2:ℝ)≤L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/2:ℝ)≤1)
  have hB : 2*L^(1/2:ℝ)*(1+L)≤4*L^2 := by
    calc
      _ ≤ 2*L*(2*L) := mul_le_mul (by linarith only [hSQ]) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hC₁ : 1+L^σ*(2*L^(1/2:ℝ)*(1+L))≤5*(L^σ*L^2) := by
    have hM := mul_le_mul_of_nonneg_left hB (by positivity : 0≤L^σ)
    have hM' : 1≤L^σ*L^2 := by
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_pow₀ hL)
    linarith only [hM,hM',show L^σ*(4*L^2)=4*(L^σ*L^2) by ring]
  have hz : 0≤1/((Y:ℝ)-1)+1/(Y:ℝ) := by
    have HY : (2:ℝ)≤Y := by exact_mod_cast hY
    exact add_nonneg (one_div_nonneg.mpr (by linarith)) (one_div_nonneg.mpr hYp.le)
  calc
    _ ≤ (5*(L^σ*L^2))*(3/L^a) :=
      mul_le_mul hC₁ hInv hz (by positivity)
    _ ≤ (5*(L^σ*L^3))*(3/L^a) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have H := mul_le_mul_of_nonneg_left hL (show 0≤5*(L^σ*L^2) by positivity)
      nlinarith only [H]
    _ = _ := by
      have hLA : L^a=L^D*L^σ*L^3 := by
        dsimp [a]
        rw [Real.rpow_add hLp,Real.rpow_add hLp,Real.rpow_natCast]
        congr 1
        exact Real.rpow_natCast L 3
      rw [hLA]
      have hLd : L^D≠0 := (Real.rpow_pos_of_pos hLp _).ne'
      have hLn : L≠0 := hLp.ne'
      field_simp
      <;> ring

#print axioms pratt_source_power_tail_numeric
end
end Pratt
