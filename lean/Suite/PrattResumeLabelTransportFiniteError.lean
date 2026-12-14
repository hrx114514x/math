import Suite.PrattResumeLabelTransportModelIntegral
import Suite.PrattResumeLabelRenewalMeanCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 2900000

/-- Exact finite transport partial-summation error with power-size uniform
first-interval error. No signed duality or infinite tail has yet been used. -/
theorem pratt_label_transport_finite_error (s V A K a : ℝ) (hs : 1≤s) (hV : s≤V)
    (hK : 0≤K) (ha : 0<a)
    (g : ℕ→ℝ) (hg : ∀ q : ℕ,(q:ℝ)≤Real.exp s→g q=0)
    (hErr : ∀ t,s≤t → |prattLabelRenewalProfile g t-prattLabelTransportProfileModel s A t|≤
      K*(t^(-a)+Real.exp s*Real.exp (-t)*s^(-a))) :
    |(∑ q∈prattLabelRootWindow s V,g q*prattLabelRootModel q)-
       A*((1/s-1/V)-(1/(2*s^2)-1/(2*V^2)))|≤(4*K+2*K/a)*s^(-a) := by
  let r := prattLabelRenewalProfile g
  let m := prattLabelTransportProfileModel s A
  let k (t : ℝ) := 1/t+1/t^2
  let D (t : ℝ) := (r t-m t)*k t
  let F (t : ℝ) := 2*K*t^(-a-1)
  let G (t : ℝ) := (2*K*s^(-a)/s)*(Real.exp s*Real.exp (-t))
  have hs₀ : 0<s := by linarith
  have hV₀ : 0<V := hs₀.trans_le hV
  have ht₀ (t : ℝ) (ht : t∈uIcc s V) : 0<t :=
    hs₀.trans_le ((uIcc_of_le hV ▸ ht).1)
  have hCk : ContinuousOn k (uIcc s V) :=
    (continuousOn_const.div continuousOn_id (fun t ht=>(ht₀ t ht).ne')).add
      (continuousOn_const.div (continuousOn_id.pow _) (fun t ht=>pow_ne_zero _ (ht₀ t ht).ne'))
  have hCF : ContinuousOn F (uIcc s V) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht=>Or.inl (ht₀ t ht).ne'))
  have hCG : Continuous G :=
    continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  have hBound (t : ℝ) (ht : s≤t) : |D t|≤F t+G t := by
    have hT₀ := hs₀.trans_le ht
    have hT₁ := hs.trans ht
    have hkt : 0≤k t := by unfold k; positivity
    have hK₂ : k t≤2/t := by
      have H : 1/t^2≤1/t := one_div_le_one_div_of_le hT₀ (by nlinarith)
      unfold k
      rw [show 2/t=1/t+1/t by ring]
      exact add_le_add_left H _
    have hR := hErr t ht
    rw [show D t=(r t-m t)*k t by rfl,abs_mul,abs_of_nonneg hkt]
    calc
      _ ≤ K*(t^(-a)+Real.exp s*Real.exp (-t)*s^(-a))*(2/t) :=
        mul_le_mul hR hK₂ hkt (by positivity)
      _ = F t + (2*K*s^(-a)/t)*(Real.exp s*Real.exp (-t)) := by
        unfold F
        rw [Real.rpow_sub hT₀,Real.rpow_one]
        ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hs₀ ht) (by positivity)) _
  have hDF : IntervalIntegrable D volume s V := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hV).mpr
    have HF : IntervalIntegrable F volume s V := hCF.intervalIntegrable
    have HG : IntervalIntegrable G volume s V := hCG.intervalIntegrable s V
    have H := (intervalIntegrable_iff_integrableOn_Ioc_of_le hV).mp (HF.add HG)
    have hR : Measurable r := pratt_label_profile_measurable g
    have hM : Measurable m := measurable_const.mul
      ((measurable_const.div measurable_id).sub
      ((measurable_const.mul ((Real.continuous_exp.comp continuous_neg).measurable)).div_const s))
    have hK' : Measurable k := (measurable_const.div measurable_id).add
      (measurable_const.div (measurable_id.pow_const 2))
    refine Integrable.mono' H ((hR.sub hM).mul hK').aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall (fun t ht=>by rw [Real.norm_eq_abs]; exact hBound t ht.1.le)
  have hDM : IntervalIntegrable (fun t=>m t*k t) volume s V := by
    have HC : ContinuousOn m (uIcc s V) := continuousOn_const.mul
      ((continuousOn_const.div continuousOn_id (fun t ht=>(ht₀ t ht).ne')).sub
        ((continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn).div_const s))
    exact (HC.mul hCk).intervalIntegrable
  have hDR : IntervalIntegrable (fun t=>r t*k t) volume s V := by
    refine (hDF.add hDM).congr ?_
    exact Filter.Eventually.of_forall (fun t=>by unfold D; ring)
  have hI : |∫ t in s..V,D t| ≤ ∫ t in s..V,(F t+G t) := by
    apply (intervalIntegral.abs_integral_le_integral_abs hV).trans
    exact intervalIntegral.integral_mono_on hV hDF.abs
      (hCF.intervalIntegrable.add (hCG.intervalIntegrable _ _)) (fun t ht=>hBound t ht.1)
  have hIF : (∫ t in s..V,F t)≤(2*K/a)*s^(-a) := by
    have HD (t : ℝ) (ht : t∈uIcc s V) :
        HasDerivAt (fun x : ℝ=>-(2*K/a)*x^(-a)) (F t) t := by
      have HH := (Real.hasDerivAt_rpow_const (p:=-a) (Or.inl (ht₀ t ht).ne')).const_mul (-(2*K/a))
      convert HH using 1
      unfold F
      field_simp [ha.ne']
      <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt HD hCF.intervalIntegrable]
    nlinarith [mul_nonneg (show 0≤2*K/a by positivity) (Real.rpow_nonneg hV₀.le (-a))]
  have hIG : (∫ t in s..V,G t)≤2*K*s^(-a) := by
    have HD (t : ℝ) :
        HasDerivAt (fun x : ℝ=>-(2*K*s^(-a)/s)*Real.exp s*Real.exp (-x)) (G t) t := by
      convert ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_mul
        (-(2*K*s^(-a)/s)*Real.exp s) using 1
      unfold G
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => HD t) (hCG.intervalIntegrable _ _)]
    have hS : Real.exp s*Real.exp (-s)=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    rw [show -(2*K*s^(-a)/s)*Real.exp s*Real.exp (-V)-
      (-(2*K*s^(-a)/s)*Real.exp s*Real.exp (-s)) =
      (2*K*s^(-a)/s)*(Real.exp s*Real.exp (-s))-(2*K*s^(-a)/s)*Real.exp s*Real.exp (-V) by ring,
      hS,mul_one]
    have H : 2*K*s^(-a)/s≤2*K*s^(-a) := div_le_self (by positivity) hs
    have H₀ : 0≤(2*K*s^(-a)/s)*Real.exp s*Real.exp (-V) := by positivity
    linarith
  have hIV : |(r V-m V)/V|≤2*K*s^(-a) := by
    have hPow := Real.rpow_le_rpow_of_nonpos hs₀ hV (neg_nonpos.mpr ha.le)
    have hExp : Real.exp s*Real.exp (-V)≤1 := by
      rw [←Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_div,abs_of_pos hV₀]
    calc
      _ ≤ |r V-m V| := div_le_self (abs_nonneg _) (hs.trans hV)
      _ ≤ K*(V^(-a)+Real.exp s*Real.exp (-V)*s^(-a)) := hErr V hV
      _ ≤ K*(s^(-a)+s^(-a)) := mul_le_mul_of_nonneg_left (add_le_add hPow
        (mul_le_of_le_one_left (Real.rpow_nonneg hs₀.le _) hExp)) hK
      _ = _ := by ring
  have hIE : (∫ t in s..V,D t)=(∫ t in s..V,r t*k t)-(∫ t in s..V,m t*k t) := by
    rw [←intervalIntegral.integral_sub hDR hDM]
    apply intervalIntegral.integral_congr
    intro t _
    unfold D
    ring
  rw [pratt_label_transport_root_partial s V hs₀ hV g hg,←pratt_label_transport_model_integral s V A hs₀ hV]
  change |(r V/V+(∫ t in s..V,r t*k t))-(m V/V+(∫ t in s..V,m t*k t))|≤_
  rw [show (r V/V+(∫ t in s..V,r t*k t))-(m V/V+(∫ t in s..V,m t*k t))=
    (r V-m V)/V + ((∫ t in s..V,r t*k t)-(∫ t in s..V,m t*k t)) by ring,←hIE]
  rw [intervalIntegral.integral_add hCF.intervalIntegrable (hCG.intervalIntegrable _ _)] at hI
  exact (abs_add_le _ _).trans ((add_le_add hIV (hI.trans (add_le_add hIF hIG))).trans_eq (by ring))

#print axioms pratt_label_transport_finite_error
end
end Pratt
