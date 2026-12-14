import Suite.PrattResumeLabelDepthLogLogTransfer
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1650000

def prattLabelSamplingThreshold (u : ℝ) : ℕ := ⌊Real.exp (u-Real.sqrt u)⌋₊

theorem pratt_label_depth_sampling_prefix_scales (δ : ℝ) (hδ : 0<δ) (hδ' : δ<1) :
    ∀ᶠ u : ℝ in atTop, let T := prattLabelSamplingThreshold u
    let N := ⌊Real.exp u⌋₊
    1≤u ∧ 0<T ∧ Real.exp u/2≤(N:ℝ) ∧
      (T:ℝ)≤2*(N:ℝ)*u^(-(5/4:ℝ)) ∧ 1/(T:ℝ)≤2*u^(-(5/4:ℝ)) ∧
      ∀ X : ℕ,T≤X→X≤N→
        (1-δ/2)*u≤Real.log (X:ℝ) ∧ Real.log (X:ℝ)≤u ∧
          u-Real.log (X:ℝ)≤2*Real.sqrt u := by
  have hSq : Tendsto (fun u : ℝ=>Real.sqrt u) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)
  have hZ : Tendsto (fun u : ℝ=>(Real.sqrt u)^(5/2:ℝ)*Real.exp (-Real.sqrt u)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,neg_one_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5/2:ℝ) 1 (by norm_num)).comp hSq
  filter_upwards [hSq.eventually (eventually_ge_atTop (max 4 (4/δ))),
    hZ.eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop (1:ℝ)] with u hs he hu
  let r := Real.sqrt u
  let T := prattLabelSamplingThreshold u
  let N := ⌊Real.exp u⌋₊
  have hu₀ : 0<u := by linarith
  have hr₀ : 0<r := Real.sqrt_pos.mpr hu₀
  have hr : 4≤r := (le_max_left _ _).trans hs
  have hr' : 4/δ≤r := (le_max_right _ _).trans hs
  have hrs : r^2=u := Real.sq_sqrt hu₀.le
  have hru : r≤u-r := by nlinarith only [hrs,mul_nonneg hr₀.le (show 0≤r-2 by linarith)]
  have hE₁ : 2≤Real.exp (u-r) := by linarith [Real.add_one_le_exp (u-r)]
  have hE₂ : 2≤Real.exp u := by linarith [Real.add_one_le_exp u]
  have hT : Real.exp (u-r)/2≤(T:ℝ) := by
    have h := Nat.lt_floor_add_one (Real.exp (u-r))
    change Real.exp (u-r)<(T:ℝ)+1 at h
    linarith
  have hN : Real.exp u/2≤(N:ℝ) := by
    have h := Nat.lt_floor_add_one (Real.exp u)
    change Real.exp u<(N:ℝ)+1 at h
    linarith
  have hT₀ : 0<(T:ℝ) := lt_of_lt_of_le (by positivity) hT
  have hT₁ : 0<T := by exact_mod_cast hT₀
  have hE : Real.exp (-r)≤u^(-(5/4:ℝ)) := by
    have hrp : r^(5/2:ℝ)=u^(5/4:ℝ) := by
      unfold r
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hu₀.le]
      congr 1
      norm_num
    change r^(5/2:ℝ)*Real.exp (-r)≤1 at he
    rw [hrp] at he
    rw [Real.rpow_neg hu₀.le,←one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hu₀ _)).mpr (by simpa only [mul_comm] using he)
  have hTupper : (T:ℝ)≤2*(N:ℝ)*u^(-(5/4:ℝ)) := by
    calc
      _ ≤ Real.exp (u-r) := Nat.floor_le (Real.exp_pos _).le
      _ = Real.exp u*Real.exp (-r) := by rw [Real.exp_sub,Real.exp_neg,div_eq_mul_inv]
      _ ≤ _ := mul_le_mul (by linarith only [hN]) hE (Real.exp_pos _).le (by positivity)
  have hTinv : 1/(T:ℝ)≤2*u^(-(5/4:ℝ)) := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0<Real.exp (u-r)/2) hT).trans ?_
    rw [show 1/(Real.exp (u-r)/2)=2*Real.exp (-(u-r)) by rw [Real.exp_neg]; ring]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by linarith only [hru] :
      -(u-r)≤-r)).trans hE) (by norm_num)
  refine ⟨hu,hT₁,hN,hTupper,hTinv,?_⟩
  intro X hXT hXN
  have hX : Real.exp (u-r)/2≤(X:ℝ) := hT.trans (by exact_mod_cast hXT)
  have hX₀ : 0<(X:ℝ) := (show 0<Real.exp (u-r)/2 by positivity).trans_le hX
  have H := Real.log_le_log (show 0<Real.exp (u-r)/2 by positivity) hX
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at H
  have hX' : (X:ℝ)≤Real.exp u := (show (X:ℝ)≤N by exact_mod_cast hXN).trans
    (Nat.floor_le (Real.exp_pos _).le)
  have hLU := (Real.log_le_log hX₀ hX').trans_eq (Real.log_exp _)
  have hΔ : u-Real.log (X:ℝ)≤2*r := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hδu : 2*r≤(δ/2)*u := by
    have hδr : 4≤δ*r := by simpa only [mul_comm] using (div_le_iff₀ hδ).mp hr'
    have h := mul_le_mul_of_nonneg_right hδr hr₀.le
    nlinarith only [h,hrs,congrArg (fun y : ℝ=>δ*y) hrs]
  exact ⟨by linarith only [hΔ,hδu],hLU,hΔ⟩

#print axioms pratt_label_depth_sampling_prefix_scales
end
end Pratt
