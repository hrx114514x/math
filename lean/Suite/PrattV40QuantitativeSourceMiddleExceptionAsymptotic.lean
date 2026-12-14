import Suite.PrattV40QuantitativeSourceMiddleLastLabels
import Suite.PrattV40QuantitativeMiddleSavingDominates
import Suite.PrattResumeHeightSourceRounding

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators
noncomputable section

theorem source_natLog_le_real_log_div (Y : ℕ) (hY : 0<Y) :
    (Nat.log 2 Y:ℝ)≤Real.log Y/Real.log 2 := by
  have H := Nat.pow_log_le_self 2 hY.ne'
  have HP : (2:ℝ)^(Nat.log 2 Y)≤Y := by exact_mod_cast H
  have HC := Real.log_le_log (by positivity : 0<(2:ℝ)^(Nat.log 2 Y)) HP
  rw [Real.log_pow] at HC
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr HC

/-  Original §8 middle terminal red set, with integer rounding of the
cutoff and explicit exponentially small reciprocal mass. -/
set_option maxHeartbeats 3500000 in
theorem source_middle_exception_eventual :
    ∃ c₃ γ : ℝ,0<c₃ ∧ 0<γ ∧ ∀ A D : ℝ,1≤A→0<D→
    ∀ᶠ T : ℕ in atTop,
      let R := Real.log T
      let G := Real.exp (γ*(sourceLogStar T:ℝ))
      let Y := Pratt.prattSourceCutoff A T
      let H := Nat.ceil ((A+1)*(T:ℝ)*R/(c₃*G))
      (∑ r∈sourceMiddleLastLabels T Y H,1/(r:ℝ))≤Real.exp (-D*(T:ℝ)) := by
  obtain ⟨c₃,γ,hc,hγ,H⟩:=source_middle_last_labels_bound
  refine ⟨c₃,γ,hc,hγ,?_⟩
  intro A D hA hD
  let c := (A+1)/(44*c₃)
  have hc0 : 0<c := by dsimp [c]; positivity
  have hA1 : 0<A+1 := by linarith
  have hT := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hR := Real.tendsto_log_atTop.comp hT
  have Hdom := hT.eventually (source_middle_saving_dominates γ c (4*(A+1)) (D+6) hγ hc0
    (by positivity) (by positivity))
  have HG := hT.eventually (source_logstar_gain_subpower γ (1/2) hγ (by norm_num))
  have Hlarge := ((tendsto_rpow_atTop (show (0:ℝ)<3/4 by norm_num)).comp hR).eventually
    (eventually_ge_atTop (c₃/(A+1)))
  let K := (2*(A+1)+1)*(A+2)
  have hK : 0<K := by dsimp [K]; positivity
  filter_upwards [H,Hdom,HG,Hlarge,hR.eventually (eventually_ge_atTop (1:ℝ)),
    hT.eventually (eventually_ge_atTop (120*K)),eventually_ge_atTop (4:ℕ)] with T hM hDom hG hLarge hR hTLarge hT4
  simp only [Function.comp_apply] at hR hTLarge hLarge
  intro R G Y J
  have hTR : (4:ℝ)≤T := by exact_mod_cast hT4
  have hTpos : (0:ℝ)<T := by linarith
  have hRt : 1≤R := hR
  have hRpos : 0<R := by linarith
  have hRY := Pratt.pratt_source_cutoff_bounds A T hA hTR hR
  have hYpos : 0<Y := by have H := hRY.1; dsimp [Y]; omega
  have hYlog : Real.log Y ≤ (A+1)*(T:ℝ)*R := hRY.2.2
  have hYlog0 : 0≤Real.log Y := Real.log_nonneg (by exact_mod_cast hYpos)
  have hGpos : 0<G := Real.exp_pos _
  have hG' : G≤R^(1/4:ℝ) := by
    rw [show (1/2:ℝ)/2=1/4 by norm_num] at hG
    exact hG
  have hGR : c₃*G≤(A+1)*R := by
    have hU : c₃/(A+1)≤R^(3/4:ℝ) := hLarge
    have HC := (div_le_iff₀ hA1).mp hU
    have H := mul_le_mul_of_nonneg_right HC (Real.rpow_nonneg hRpos.le (1/4:ℝ))
    have HR : R^(3/4:ℝ)*R^(1/4:ℝ)=R := by
      rw [←Real.rpow_add hRpos,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
    calc
      _ ≤ c₃*R^(1/4:ℝ) := mul_le_mul_of_nonneg_left hG' hc.le
      _ ≤ _ := H.trans_eq (by
        calc
          _ = (A+1)*(R^(3/4:ℝ)*R^(1/4:ℝ)) := by ring
          _ = _ := congrArg ((A+1)*·) HR)
  have hJ : T≤J := by
    have HH := Nat.le_ceil ((A+1)*(T:ℝ)*R/(c₃*G))
    have H : (T:ℝ)≤(A+1)*(T:ℝ)*R/(c₃*G) :=
      (le_div_iff₀ (mul_pos hc hGpos)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hGR hTpos.le])
    exact_mod_cast H.trans HH
  have hB : Real.log Y≤c₃*G*J := by
    have HH := Nat.le_ceil ((A+1)*(T:ℝ)*R/(c₃*G))
    have HH' := (div_le_iff₀ (mul_pos hc hGpos)).mp HH
    exact hYlog.trans (by nlinarith)
  have hSum := hM Y J hYpos hJ hB
  refine hSum.trans ?_
  let e := 4*Real.log R/R
  have he : 0≤e := by dsimp [e]; exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hR)) hRpos.le
  have hLog2 : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLnum : (Nat.log 2 Y:ℝ)≤2*Real.log Y := by
    refine (source_natLog_le_real_log_div Y hYpos).trans ?_
    apply (div_le_iff₀ (show 0<Real.log 2 by linarith)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hLog2 hYlog0]
  have hRle : R≤T := by
    have H := Real.log_le_sub_one_of_pos hTpos
    dsimp [R]
    linarith
  have hYlog2 : Real.log Y≤(A+1)*(T:ℝ)^2 :=
    hYlog.trans ((mul_le_mul_of_nonneg_left hRle (show 0≤(A+1)*(T:ℝ) by positivity)).trans_eq (by ring))
  have hTT : (1:ℝ)≤(T:ℝ)^2 := by nlinarith
  have hF1 : ((Nat.log 2 Y+1:ℕ):ℝ)≤(2*(A+1)+1)*(T:ℝ)^2 := by
    push_cast
    nlinarith
  have hF2 : 1+Real.log Y≤(A+2)*(T:ℝ)^2 := by nlinarith
  have hPol : ((Nat.log 2 Y+1:ℕ):ℝ)*(1+Real.log Y)≤Real.exp T := by
    have HE := Real.pow_div_factorial_le_exp (T:ℝ) hTpos.le 5
    norm_num at HE
    have hK' : 120*K≤(T:ℝ) := hTLarge
    have H := mul_le_mul_of_nonneg_right hK' (show 0≤(T:ℝ)^4 by positivity)
    have HP := mul_le_mul hF1 hF2 (by positivity) (by positivity)
    change _ ≤ Real.exp (T:ℝ)
    dsimp [K] at H
    nlinarith
  have hE : (Y:ℝ)^e≤Real.exp (4*(A+1)*(T:ℝ)*Real.log R) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast hYpos)]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left hYlog he
    rw [mul_comm (Real.log (Y:ℝ))]
    refine H.trans_eq ?_
    dsimp [e]
    field_simp <;> ring
  have hJReal := Nat.le_ceil ((A+1)*(T:ℝ)*R/(c₃*G))
  have hSave : c*(T:ℝ)*R^(3/4:ℝ)/G≤ (J:ℝ)/(44*R^(1/4:ℝ)) := by
    have H := div_le_div_of_nonneg_right hJReal (show 0≤44*R^(1/4:ℝ) by positivity)
    convert H using 1
    dsimp [c]
    have HR : R^(3/4:ℝ)*R^(1/4:ℝ)=R := by
      rw [←Real.rpow_add hRpos,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
    have hRP := Real.rpow_pos_of_pos hRpos (1/4:ℝ)
    have hp : R^(3/4:ℝ)=R/R^(1/4:ℝ) := (eq_div_iff hRP.ne').mpr HR
    rw [hp]
    field_simp <;> ring
  have hTail : Real.exp (-((J:ℝ)/(44*R^(1/4:ℝ))))≤Real.exp (-(c*(T:ℝ)*R^(3/4:ℝ)/G)) :=
    Real.exp_le_exp.mpr (neg_le_neg hSave)
  refine (mul_le_mul (mul_le_mul (mul_le_mul hPol hE (by positivity) (by positivity)) (le_refl _) (by positivity) (by positivity))
    hTail (by positivity) (by positivity)).trans ?_
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [R,G] at *
  linarith [hDom]

#print axioms source_middle_exception_eventual
end
end QuantitativePratt
