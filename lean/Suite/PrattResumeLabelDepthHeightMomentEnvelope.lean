import Suite.PrattResumeLabelDepthHeightMoments
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1250000

theorem pratt_label_depth_moment_envelope_fourth_power :
    ∀ᶠ u : ℝ in atTop, (1+Real.log u*Real.log (2+Real.log u))^4 ≤ 81*(u^(1/10:ℝ)) := by
  have hL := (isLittleO_log_rpow_atTop (r:=1/80) (by norm_num)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [hL,eventually_ge_atTop (1:ℝ)] with u hL hu
  have hu₀ : 0<u := by linarith
  have ht : 0≤Real.log u := Real.log_nonneg hu
  let v := u^(1/80:ℝ)
  have hv : 1≤v := Real.one_le_rpow hu (by norm_num)
  have hv₀ : 0≤u^(1/80:ℝ) := by positivity
  have hT : Real.log u≤v := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg hv₀,one_mul,v] using hL
  have hl : Real.log (2+Real.log u) ≤ 2+Real.log u-1 := Real.log_le_sub_one_of_pos (by positivity)
  have hM := mul_le_mul hT (show Real.log (2+Real.log u)≤v+1 by linarith) (Real.log_nonneg (by linarith))
    (by linarith : 0≤v)
  have hBase : 1+Real.log u*Real.log (2+Real.log u)≤3*v^2 := by
    nlinarith only [hM,hv,mul_nonneg (show 0≤v-1 by linarith) (show 0≤2*v+1 by linarith)]
  have hh := pow_le_pow_left₀ (by linarith [mul_nonneg ht (Real.log_nonneg (show 1≤2+Real.log u by linarith))] : 0≤1+Real.log u*Real.log (2+Real.log u)) hBase 4
  refine hh.trans_eq ?_
  calc
    (3*v^2)^4=81*v^8 := by ring
    _=81*u^(1/10:ℝ) := by
      rw [show v^8=u^(1/10:ℝ) by
        change (u^(1/80:ℝ))^8=_
        rw [←Real.rpow_natCast (u^(1/80:ℝ)) 8,←Real.rpow_mul hu₀.le]
        congr 1
        norm_num]


theorem pratt_label_depth_shifted_height_fourth (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      (∑ p∈prattLabelExpPrimeCut u,((height p:ℝ)+Real.log u)^4)/
        ((prattLabelExpPrimeCut u).card:ℝ)≤K*u^(1/10:ℝ) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_height_moments H 4
  refine ⟨8*81*(K+1),by positivity,?_⟩
  have hT := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1))
  filter_upwards [HK,pratt_label_depth_moment_envelope_fourth_power,hT] with u hu he ht
  let P := prattLabelExpPrimeCut u
  let T := Real.log u
  let Z := 1+T*Real.log (2+T)
  have hT' : 0≤T := (Real.exp_pos _).le.trans ht
  have hTz : T≤Z := by
    have H := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1≤2+T by linarith)
    rw [Real.log_exp] at H
    unfold Z
    nlinarith only [mul_le_mul_of_nonneg_left H hT']
  have H₀ (p : ℕ) (hp : p∈P) : ((height p:ℝ)+T)^4≤8*((height p:ℝ)^4+T^4) := by
    have h₀ : (0:ℝ)≤(height p:ℝ) := Nat.cast_nonneg _
    have hA : ((height p:ℝ)+T)^2≤2*((height p:ℝ)^2+T^2) := by nlinarith only [sq_nonneg ((height p:ℝ)-T)]
    have H := pow_le_pow_left₀ (sq_nonneg ((height p:ℝ)+T)) hA 2
    nlinarith only [H,sq_nonneg ((height p:ℝ)^2-T^2)]
  have H₁ : (∑ p∈P,((height p:ℝ)+T)^4)/(P.card:ℝ)≤
      8*((∑ p∈P,(height p:ℝ)^4)/(P.card:ℝ)+T^4) := by
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum H₀) (by positivity)).trans ?_
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_div_assoc,add_div]
    by_cases h : (P.card:ℝ)=0
    · simp [h,pow_nonneg hT']
    · rw [mul_div_cancel_left₀ _ h]
  refine (H₁.trans (mul_le_mul_of_nonneg_left (add_le_add hu (pow_le_pow_left₀ hT' hTz 4)) (by norm_num))).trans ?_
  change 8*(K*Z^4+Z^4)≤_
  rw [show 8*(K*Z^4+Z^4)=8*(K+1)*Z^4 by ring]
  have H : Z^4≤81*u^(1/10:ℝ) := he
  exact (mul_le_mul_of_nonneg_left H (show 0≤8*(K+1) by positivity)).trans_eq (by ring)

/-- The actual global second-moment budget for the phase-linearization error. -/
theorem pratt_labels_depth_shifted_height_second (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      (∑ p∈prattLabelExpPrimeCut u,((height p:ℝ)+Real.log u)^2)/
        ((prattLabelExpPrimeCut u).card:ℝ)≤K*u^(1/20:ℝ) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_height_moments H 2
  have hT := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1))
  refine ⟨18*(K+1),by positivity,?_⟩
  filter_upwards [HK,pratt_label_depth_moment_envelope_fourth_power,hT,
    eventually_ge_atTop (1:ℝ)] with u hu he ht hU
  let P := prattLabelExpPrimeCut u
  let T := Real.log u
  let Z := 1+T*Real.log (2+T)
  have hT' : 0≤T := (Real.exp_pos _).le.trans ht
  have hTz : T≤Z := by
    have H := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1≤2+T by linarith)
    rw [Real.log_exp] at H
    unfold Z
    nlinarith only [mul_le_mul_of_nonneg_left H hT']
  have H₀ (p : ℕ) (hp : p∈P) : ((height p:ℝ)+T)^2≤2*((height p:ℝ)^2+T^2) := by
    nlinarith only [sq_nonneg ((height p:ℝ)-T)]
  have H₁ : (∑ p∈P,((height p:ℝ)+T)^2)/(P.card:ℝ)≤
      2*((∑ p∈P,(height p:ℝ)^2)/(P.card:ℝ)+T^2) := by
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum H₀) (by positivity)).trans ?_
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_div_assoc,add_div]
    by_cases h : (P.card:ℝ)=0
    · simp [h,pow_nonneg hT']
    · rw [mul_div_cancel_left₀ _ h]
  refine (H₁.trans (mul_le_mul_of_nonneg_left (add_le_add hu (pow_le_pow_left₀ hT' hTz 2)) (by norm_num))).trans ?_
  have H : Z^4≤81*u^(1/10:ℝ) := he
  have H₂ : Z^2≤9*u^(1/20:ℝ) := by
    have hpow : (9*u^(1/20:ℝ))^2=81*u^(1/10:ℝ) := by
      rw [mul_pow,←Real.rpow_natCast (u^(1/20:ℝ)) 2,←Real.rpow_mul (by linarith : 0≤u)]
      norm_num
    nlinarith only [H,hpow, sq_nonneg (Z^2-9*u^(1/20:ℝ)),
      show 0≤9*u^(1/20:ℝ) by positivity]
  change 2*(K*Z^2+Z^2)≤_
  rw [show 2*(K*Z^2+Z^2)=2*(K+1)*Z^2 by ring]
  exact (mul_le_mul_of_nonneg_left H₂ (show 0≤2*(K+1) by positivity)).trans_eq (by ring)

#print axioms pratt_label_depth_moment_envelope_fourth_power
#print axioms pratt_label_depth_shifted_height_fourth
#print axioms pratt_labels_depth_shifted_height_second
end
end Pratt
