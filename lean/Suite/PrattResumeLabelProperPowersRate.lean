import Suite.PrattResumeLabelProperPowers
import Suite.PrattResumeLabelModelLogSquare

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000

/-- Genuine exceptional prime powers carry a power saving even with divisor
multiplicities; this is the unconditional arithmetic input for Λ→primes. -/
theorem pratt_label_proper_power_dyadic_divisors (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop,
    (∑ h∈prattLabelProperPowersShift (2*X),(h.divisors.card:ℝ))≤
      K*(X:ℝ)*(Real.log (X:ℝ))^(-A) := by
  let C := 1024/Real.log 2
  let K := 2*Real.sqrt C
  have hL : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0<C := by unfold C; positivity
  have hK : 0<K := by unfold K; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hLog.eventually (eventually_ge_atTop (16:ℝ)),
    (Real.tendsto_log_atTop.comp hLog).eventually (eventually_ge_atTop (1:ℝ)),
    hLog.eventually (pratt_label_model_log_square_dominated (A+4) (by linarith))]
    with X hX hU hLU hS
  let U := Real.log (X:ℝ)
  let N := 2*X
  have hU₀ : 0<U := by change 16≤U at hU; linarith
  have hU₁ : 1≤U := by change 16≤U at hU; linarith
  have hXN : 0<(X:ℝ) := by exact_mod_cast hX
  have hN : 0<N := by unfold N; omega
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN
  have hLogN : Real.log (N:ℝ)≤U+1 := by
    unfold N U
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hXN.ne']
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hL2 : (N.log2:ℝ)≤2*U/Real.log 2 := by
    have hPow : (2:ℝ)^N.log2≤(N:ℝ) := by exact_mod_cast Nat.log2_self_le hN.ne'
    have H := Real.log_le_log (show 0<(2:ℝ)^N.log2 by positivity) hPow
    rw [Real.log_pow] at H
    exact (le_div_iff₀ hL).mpr (by linarith only [H,hLogN,hU₁])
  have hSqrt : (N.sqrt:ℝ)≤(N:ℝ)^(1/2:ℝ) := by
    have H : (N.sqrt:ℝ)^2≤(N:ℝ) := by exact_mod_cast Nat.sqrt_le' N
    simpa only [←Real.sqrt_eq_rpow,Real.sqrt_sq (by positivity : (0:ℝ)≤N.sqrt)] using Real.sqrt_le_sqrt H
  have hDM := pratt_label_proper_power_divisor_sum N
  change (∑ h∈prattLabelProperPowersShift N,(h.divisors.card:ℝ))≤K*(X:ℝ)*U^(-A)
  refine hDM.trans ?_
  have hdom : (((N.sqrt*N.log2:ℕ):ℝ)*(N:ℝ)*(1+Real.log (N:ℝ))^7)≤
      (Real.sqrt C*((N:ℝ)^(3/4:ℝ))*U^4)^2 := by
    have HA : 0≤1+Real.log (N:ℝ) := by
      have H := Real.log_nonneg (by exact_mod_cast hN : 1≤(N:ℝ))
      linarith
    have Hbase : 1+Real.log (N:ℝ)≤2*U := by
      have H : 16≤U := hU
      linarith only [hLogN,H]
    rw [Nat.cast_mul]
    calc
      _ ≤ (((N:ℝ)^(1/2:ℝ))*(2*U/Real.log 2))*(N:ℝ)*(2*U)^7 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul hSqrt hL2 (by positivity) (by positivity)) (by positivity))
          (pow_le_pow_left₀ HA Hbase _) (pow_nonneg HA _) (by positivity)
      _ = (256/Real.log 2)*((N:ℝ)^(1/2:ℝ))*(N:ℝ)*U^8 := by ring
      _ ≤ C*((N:ℝ)^(1/2:ℝ))*(N:ℝ)*U^8 := by
        have H : 256/Real.log 2≤C := by unfold C; exact div_le_div_of_nonneg_right (by norm_num) hL.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right H (by positivity)) hNr.le) (by positivity)
      _ = _ := by
        rw [mul_pow,mul_pow,Real.sq_sqrt hC.le,←Real.rpow_natCast ((N:ℝ)^(3/4:ℝ)) 2,
          ←Real.rpow_mul hNr.le]
        norm_num only [Nat.cast_ofNat]
        have Hq : (N:ℝ)^(1/2:ℝ)*(N:ℝ)=(N:ℝ)^(3/2:ℝ) := by
          calc
            _ = (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [←Real.rpow_add hNr]; norm_num
        calc
          _ = C*((N:ℝ)^(1/2:ℝ)*(N:ℝ))*U^8 := by ring
          _ = _ := by rw [Hq]; ring
  have hCauchy := Real.sqrt_le_sqrt hdom
  rw [Real.sqrt_sq (by positivity : 0≤Real.sqrt C*(N:ℝ)^(3/4:ℝ)*U^4)] at hCauchy
  refine hCauchy.trans ?_
  have hNpow : (N:ℝ)^(3/4:ℝ)≤2*(X:ℝ)^(3/4:ℝ) := by
    unfold N
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hXN.le]
    have H : (2:ℝ)^(3/4:ℝ)≤(2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at H
    exact mul_le_mul_of_nonneg_right H (by positivity)
  have hA' : (X:ℝ)^(3/4:ℝ)*U^4≤(X:ℝ)*U^(-A) := by
    have HH : (A+4)*Real.log U≤U/4 := by
      have HL : 1≤Real.log U := hLU
      have HS : Real.log U≤(Real.log U)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right HL (show 0≤Real.log U by linarith)]
      have H1 := mul_le_mul_of_nonneg_left HS (by linarith : 0≤A+4)
      have H2 : Real.sqrt U≤U/4 := by
        have Hu : 16≤U := hU
        have HT := Real.sqrt_le_sqrt Hu
        norm_num at HT
        have Ht : 4≤Real.sqrt U := HT
        have H3 := mul_le_mul_of_nonneg_right Ht (Real.sqrt_nonneg U)
        nlinarith only [H3,Real.mul_self_sqrt hU₀.le]
      exact H1.trans (hS.trans H2)
    have eX : (X:ℝ)^(3/4:ℝ)=Real.exp (U*(3/4:ℝ)) := by rw [Real.rpow_def_of_pos hXN]
    have eU : U^4=Real.exp (Real.log U*4) := by
      rw [←Real.rpow_natCast U 4,Real.rpow_def_of_pos hU₀]
      norm_num
    have eA : U^(-A)=Real.exp (Real.log U*(-A)) := Real.rpow_def_of_pos hU₀ (-A)
    calc
      _ = Real.exp (U*(3/4:ℝ)+Real.log U*4) := by rw [eX,eU,Real.exp_add]
      _ ≤ Real.exp (U+Real.log U*(-A)) := Real.exp_le_exp.mpr (by nlinarith only [HH])
      _ = _ := by rw [Real.exp_add,eA]; congr 1; exact Real.exp_log hXN
  calc
    _ ≤ Real.sqrt C*(2*(X:ℝ)^(3/4:ℝ))*U^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNpow (Real.sqrt_nonneg _)) (by positivity)
    _ = K*((X:ℝ)^(3/4:ℝ)*U^4) := by unfold K; ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hA' hK.le using 1 <;> ring

#print axioms pratt_label_proper_power_dyadic_divisors
end
end Pratt
