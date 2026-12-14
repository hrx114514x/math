import Suite.PrattResumeAffineScales

namespace Pratt
noncomputable section
set_option maxHeartbeats 1000000

/-- The additive finite sieve endpoint error is absorbed at the exact
    dimension-k source scale, rather than left as an additional term. -/
theorem pratt_affine_endpoint_absorb (L U R : ℝ) (k : ℕ)
    (hL : 20≤L) (hU : U=Real.log L) (hU2 : 2≤U) (hk : 0<k)
    (hkl : 100000*(k:ℝ)*U≤L)
    (hR : 0<R) (hRL : Real.log R≤L/8) :
    4*Real.exp (L/4) ≤ (Real.exp L/R)*
      ((10000*Real.exp 12)*(k:ℝ)*U/L)^k := by
  have hLp : 0<L := by linarith
  have hkp : (1:ℝ)≤k := by exact_mod_cast hk
  have hE : 1≤Real.exp 12 := by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hBase : 1/L≤((10000*Real.exp 12)*(k:ℝ)*U)/L := by
    apply div_le_div_of_nonneg_right _ hLp.le
    have hKUp : (1:ℝ)≤(k:ℝ)*U := by
      have H := mul_le_mul hkp (show (1:ℝ)≤U by linarith) (by norm_num) (by positivity : 0≤(k:ℝ))
      simpa only [one_mul] using H
    have hE' : (1:ℝ)≤10000*Real.exp 12 := by linarith
    have H := mul_le_mul hE' hKUp (by norm_num : (0:ℝ)≤1) (by positivity : 0≤10000*Real.exp 12)
    simpa only [one_mul,←mul_assoc] using H
  have hPow := pow_le_pow_left₀ (show 0≤1/L by positivity) hBase k
  have hPowid : (1/L)^k=Real.exp (-(k:ℝ)*U) := by
    rw [one_div,←Real.exp_log hLp,←Real.exp_neg,←Real.exp_nat_mul,hU]
    congr 1
    ring
  rw [hPowid] at hPow
  have HR := Real.exp_le_exp.mpr hRL
  rw [Real.exp_log hR] at HR
  have hRexp : Real.exp (L-L/8)≤Real.exp L/R := by
    rw [Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hR HR
  have hlog4 : Real.log 4≤3 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))
    linarith
  calc
    _ = Real.exp (Real.log 4+L/4) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]
    _ ≤ Real.exp (L-L/8-(k:ℝ)*U) := by
      apply Real.exp_le_exp.mpr
      linarith only [hL,hlog4,hkl]
    _ = Real.exp (L-L/8)*Real.exp (-(k:ℝ)*U) := by
      rw [show L-L/8-(k:ℝ)*U=(L-L/8)+(-(k:ℝ)*U) by ring,Real.exp_add]
    _ ≤ _ := mul_le_mul hRexp hPow (Real.exp_pos _).le (by positivity)

/-- The complete signed geometric density main term fits the original
    rate with only one absolute multiplicative constant in the base. -/
theorem pratt_affine_main_rate (L U Y v β : ℝ) (k : ℕ)
    (hL : 0<L) (hU : 0<U) (hk : 0<k) (hY : 1≤Y)
    (hYLog : 1+Real.log Y≤7*U) (hβ : β≤1)
    (hv : L/(32*(30*(k:ℝ)+1))≤v) :
    Real.exp (4/3)*(((1+Real.log Y)*Real.exp (8+2*β))/v)^k ≤
      (((10000*Real.exp 12)*(k:ℝ)*U)/L)^k := by
  let d := 32*(30*(k:ℝ)+1)
  let t := ((10000*Real.exp 12)*(k:ℝ)*U)/L
  let A := 1+Real.log Y
  let r := A*Real.exp (8+2*β)/v
  have hkp : (1:ℝ)≤k := by exact_mod_cast hk
  have hA : 0≤A := by unfold A; linarith [Real.log_nonneg hY]
  have hd : 0<d := by unfold d; positivity
  have hv0 : 0<v := (by positivity : 0<L/d).trans_le hv
  have hρ : 0≤r := by unfold r; positivity
  have HExp : Real.exp (4/3)*Real.exp (8+2*β)≤Real.exp 12 := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hRD : Real.exp (4/3)*r≤t := by
    calc
      _ = A*(Real.exp (4/3)*Real.exp (8+2*β))/v := by unfold r; ring
      _ ≤ (7*U)*Real.exp 12/v := by
        apply div_le_div_of_nonneg_right _ hv0.le
        exact mul_le_mul hYLog HExp (by positivity) (by positivity)
      _ ≤ (7*U)*Real.exp 12/(L/d) := div_le_div_of_nonneg_left (by positivity) (by positivity) hv
      _ = ((7*U)*Real.exp 12*d)/L := by rw [div_div_eq_mul_div]
      _ ≤ t := by
        unfold t
        apply div_le_div_of_nonneg_right _ hL.le
        have H : d≤(992:ℝ)*k := by unfold d; linarith
        have H' := mul_le_mul_of_nonneg_left H (show 0≤(7*U)*Real.exp 12 by positivity)
        nlinarith [show 0≤(k:ℝ)*U*Real.exp 12 by positivity]
  have hExp : 1≤Real.exp (4/3) := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  have hEPow : Real.exp (4/3)≤(Real.exp (4/3))^k := by
    simpa only [pow_one] using (pow_le_pow_right₀ hExp (show 1≤k from hk))
  change Real.exp (4/3)*r^k≤t^k
  calc
    _ ≤ (Real.exp (4/3))^k*r^k := mul_le_mul_of_nonneg_right hEPow (pow_nonneg hρ _)
    _ = (Real.exp (4/3)*r)^k := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hRD _

#print axioms pratt_affine_endpoint_absorb
#print axioms pratt_affine_main_rate
end
end Pratt
