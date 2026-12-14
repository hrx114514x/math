import Suite.PrattV40QuantitativeSourcePowerThresholdRounding
import Suite.PrattV40QuantitativeLogStarGainSubpower

namespace QuantitativePratt
open Classical Filter
noncomputable section

set_option maxHeartbeats 1600000 in
theorem source_fixed_log_parameter_numeric (γ c₀ : ℝ) (hγ : 0<γ) (hc₀ : 0<c₀) :
    ∀ᶠ T : ℝ in atTop,
      let R := Real.log T
      let G := Real.exp (γ*(sourceLogStar T:ℝ))
      let K := R-2*Real.log R-γ*(sourceLogStar T:ℝ)+(2000/c₀+1)
      let y := Nat.floor (Real.exp T/T^2)
      let Q := Real.log y
      let e := K/Q
      2≤y ∧ R^(1/4:ℝ)≤y ∧ (y:ℝ)≤Real.exp T/T^2 ∧
      0<e ∧ e≤1 ∧ R/(2*T)≤e ∧ e*T≤K+1 ∧
      e*(c₀*G)*(11*R^(1/4:ℝ))≤1 ∧
      (56/5:ℝ)*Real.exp (-e*Q)/(Q*e)≤e*(c₀*G)/32 := by
  let C := 2000/c₀+1
  have hC : 0<C := by dsimp [C]; positivity
  let Z := 64*(c₀+1)
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hSmall := (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).bound (show 0<(1/16:ℝ) by norm_num)
  have hLogGrow := Real.tendsto_log_atTop
  filter_upwards [source_logstar_gain_subpower γ (1/2) hγ (by norm_num),hLogGrow.eventually hSmall,
    hLogGrow.eventually (eventually_ge_atTop (max 4 (2*C))),
    hLogGrow.eventually (eventually_ge_atTop (24*Z+1)),
    eventually_ge_atTop (48:ℝ)] with T hG hSm hR hRbig hT
  intro R G K y Q e
  have hT0 : 0<T := by linarith
  have hR4 : 4≤R := (le_max_left _ _).trans hR
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hL0 : 0≤Real.log R := Real.log_nonneg hR1
  have hRL : Real.log R≤R/16 := by
    change ‖Real.log R‖≤(1/16:ℝ)*‖R^(1:ℝ)‖ at hSm
    simpa [Real.norm_eq_abs,abs_of_nonneg hL0,abs_of_pos hR0,div_eq_mul_inv,mul_comm] using hSm
  have hG' : G≤R^(1/4:ℝ) := by
    rw [show (1/2:ℝ)/2=1/4 by norm_num] at hG
    exact hG
  have hGainLog : γ*(sourceLogStar T:ℝ)≤Real.log R/4 := by
    have H := Real.log_le_log (Real.exp_pos (γ*(sourceLogStar T:ℝ))) hG'
    change Real.log (Real.exp (γ*(sourceLogStar T:ℝ)))≤Real.log (R^(1/4:ℝ)) at H
    rw [Real.log_exp,Real.log_rpow hR0] at H
    linarith
  have hKlow : R/2≤K := by dsimp [K]; dsimp [C] at hC; linarith
  have hK0 : 0<K := (by positivity : 0<R/2).trans_le hKlow
  have hKhigh : K≤2*R := by
    have HC : 2*C≤R := (le_max_right _ _).trans hR
    have hF : 0≤γ*(sourceLogStar T:ℝ) := by positivity
    dsimp [K,C] at HC ⊢
    linarith
  have hRsmall : R^2/T≤1/Z := by
    have H := Real.pow_div_factorial_le_exp R hR0.le 4
    norm_num at H
    have hTex : Real.exp R=T := Real.exp_log hT0
    rw [hTex] at H
    have hRbig' : 24*Z+1≤R := hRbig
    have hRbig₀ : 24*Z≤R^2 := by nlinarith
    have hProd := mul_le_mul_of_nonneg_right hRbig₀ (show 0≤R^2 by positivity)
    apply (div_le_div_iff₀ hT0 hZ).mpr
    nlinarith
  have hTR : R≤T := by dsimp [R]; linarith [Real.log_le_sub_one_of_pos hT0]
  have hYval : 2≤Real.exp T/T^2 := by
    have H := Real.pow_div_factorial_le_exp T hT0.le 4
    norm_num at H
    apply (le_div_iff₀ (show 0<T^2 by positivity)).mpr
    nlinarith [mul_nonneg (show 0≤T^2-48 by nlinarith) (show 0≤T^2 by positivity)]
  have hYbig : T≤Real.exp T/T^2/2 := by
    have H := Real.pow_div_factorial_le_exp T hT0.le 4
    norm_num at H
    have hXX := mul_nonneg (show 0≤T-48 by linarith) (show 0≤T^3 by positivity)
    rw [div_div]
    exact (le_div_iff₀ (show 0<T^2*2 by positivity)).mpr (by nlinarith)
  have hYhalf : Real.exp T/T^2/2≤(y:ℝ) := by
    dsimp [y]
    linarith [Nat.lt_floor_add_one (Real.exp T/T^2)]
  have hy2 : 2≤y := Nat.le_floor (by exact_mod_cast hYval)
  have hy0 : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  have hyUp : (y:ℝ)≤Real.exp T/T^2 := Nat.floor_le (by positivity)
  have hYscaled : R^(1/4:ℝ)≤(y:ℝ) := by
    have HP : R^(1/4:ℝ)≤R := by
      simpa using Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (1/4:ℝ)≤1)
    exact HP.trans (hTR.trans (hYbig.trans hYhalf))
  have hQlow : T-2*R-Real.log 2≤Q := by
    have H := Real.log_le_log (show 0<Real.exp T/T^2/2 by positivity) hYhalf
    rw [Real.log_div (by positivity) (by norm_num),Real.log_div (Real.exp_pos _).ne' (by positivity),
      Real.log_exp,Real.log_pow] at H
    exact H
  have hQup : Q≤T-2*R := by
    have H := Real.log_le_log hy0 hyUp
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_pow] at H
    exact H
  have hlog2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hRsmall' : Z*R^2≤T := by
    simpa only [mul_comm (R^2) Z,one_mul] using (div_le_div_iff₀ hT0 hZ).mp hRsmall
  have hZ32 : (32:ℝ)≤Z := by dsimp only [Z]; linarith
  have hT32 : 32*R^2≤T := (mul_le_mul_of_nonneg_right hZ32 (by positivity)).trans hRsmall'
  have hRSquare : R≤R^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hR1) hR0.le]
  have hTR32 : 32*R≤T := (mul_le_mul_of_nonneg_left hRSquare (by norm_num)).trans hT32
  have hQhalf : T/2≤Q := by linarith only [hTR32,hR1,hQlow,hlog2]
  have hQ0 : 0<Q := by linarith
  have he0 : 0<e := div_pos hK0 hQ0
  have hEhi : e≤4*R/T := by
    refine (div_le_div_of_nonneg_right hKhigh hQ0.le).trans ?_
    exact (div_le_div_of_nonneg_left (by positivity : 0≤2*R) (by positivity : 0<T/2) hQhalf).trans_eq (by ring)
  have hElo : R/(2*T)≤e := by
    have H := div_le_div_of_nonneg_left (by positivity : 0≤R/2) hQ0 (show Q≤T by linarith)
    rw [show R/2/T=R/(2*T) by ring] at H
    exact H.trans (div_le_div_of_nonneg_right hKlow hQ0.le)
  have he1 : e≤1 := hEhi.trans ((div_le_one hT0).mpr (by linarith only [hTR32,hR0]))
  have hRcap : e*T≤K+1 := by
    have hEQ : e*Q=K := (div_mul_cancel₀ _ hQ0.ne')
    have hDiff : T-Q≤3*R := by linarith
    have H := mul_le_mul hEhi hDiff (by linarith : 0≤T-Q) (by positivity : 0≤4*R/T)
    have H' : 4*R/T*(3*R)≤1 := (by
      rw [show 4*R/T*(3*R)=12*R^2/T by ring]
      exact (div_le_one hT0).mpr (by linarith only [hT32,sq_nonneg R]))
    calc e*T = e*Q+e*(T-Q) := by ring
         _ ≤ K+1 := by rw [hEQ]; exact add_le_add_left (H.trans H') _
  have hBaseSq : R^(1/4:ℝ)*R^(1/4:ℝ)≤R := by
    rw [←Real.rpow_add hR0]
    simpa using Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (1/4:ℝ)+(1/4:ℝ)≤1)
  have hα : e*(c₀*G)*(11*R^(1/4:ℝ))≤1 := by
    have HH := mul_le_mul hEhi (mul_le_mul_of_nonneg_left hG' hc₀.le)
      (by positivity : 0≤c₀*G) (by positivity : 0≤4*R/T)
    have HH := mul_le_mul_of_nonneg_right HH (show 0≤11*R^(1/4:ℝ) by positivity)
    refine HH.trans ?_
    have Hex : 44*c₀*(R^2/T)≤1 := by
      refine (mul_le_mul_of_nonneg_left hRsmall (by positivity)).trans ?_
      rw [mul_one_div]
      apply (div_le_one hZ).mpr
      dsimp only [Z]
      linarith
    have HB : (4*R/T)*(c₀*R^(1/4:ℝ))*(11*R^(1/4:ℝ))≤44*c₀*(R^2/T) := by
      calc
        _ = (44*c₀*R/T)*(R^(1/4:ℝ)*R^(1/4:ℝ)) := by ring
        _ ≤ (44*c₀*R/T)*R := mul_le_mul_of_nonneg_left hBaseSq (by positivity)
        _ = _ := by ring
    exact HB.trans Hex
  refine ⟨hy2,hYscaled,hyUp,he0,he1,hElo,hRcap,hα,?_⟩
  have hEQ : e*Q=K := div_mul_cancel₀ _ hQ0.ne'
  have hEx : Real.exp (-e*Q)=Real.exp (-C)*G*R^2/T := by
    rw [neg_mul,hEQ]
    have H : -K=(-C+γ*(sourceLogStar T:ℝ))+(2*Real.log R)-R := by dsimp [K,C]; ring
    rw [H,Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log hT0]
    have HH : Real.exp (2*Real.log R)=R^2 := by rw [mul_comm,Real.exp_mul,Real.exp_log hR0,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
    rw [HH]
  have hEc : Real.exp (-C)≤c₀/2000 := by
    rw [Real.exp_neg,←one_div,show c₀/2000=1/(2000/c₀) by field_simp]
    have hC' : 2000/c₀≤C := by dsimp only [C]; linarith
    have hExp : C≤Real.exp C := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp C)
    exact one_div_le_one_div_of_le (by positivity) (hC'.trans hExp)
  rw [hEx,mul_comm Q e,hEQ]
  have hTail : (56/5:ℝ)*(Real.exp (-C)*G*R^2/T)/K≤(112/5:ℝ)*Real.exp (-C)*G*R/T := by
    have HK := div_le_div_of_nonneg_left (by positivity : 0≤(56/5:ℝ)*(Real.exp (-C)*G*R^2/T))
      (by positivity : 0<R/2) hKlow
    exact HK.trans_eq (by field_simp <;> ring)
  have hM : (112/5:ℝ)*Real.exp (-C)*G*R/T≤(R/(2*T))*(c₀*G)/32 := by
    have HH : (112/5:ℝ)*Real.exp (-C)≤c₀/64 := by
      have h := mul_le_mul_of_nonneg_left hEc (show (0:ℝ)≤112/5 by norm_num)
      linarith only [h,hc₀]
    calc
      _ = ((112/5:ℝ)*Real.exp (-C))*(G*R/T) := by ring
      _ ≤ (c₀/64)*(G*R/T) := mul_le_mul_of_nonneg_right HH (by positivity)
      _ = _ := by ring
  exact hTail.trans (hM.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hElo (by positivity)) (by norm_num)))

#print axioms source_fixed_log_parameter_numeric
end
end QuantitativePratt
