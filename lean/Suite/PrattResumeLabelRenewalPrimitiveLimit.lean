import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Pratt
open MeasureTheory Set Filter Real
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 2500000

private theorem pratt_label_integral_power_tail_finite (a u v : ℝ) (ha : 0<a)
    (hu : 0<u) (huv : u≤v) :
    (∫ t in u..v,t^(-a-1))=(u^(-a)-v^(-a))/a := by
  have H (t : ℝ) (ht : t∈uIcc u v) :
      HasDerivAt (fun t : ℝ=>t^(-a)/(-a)) (t^(-a-1)) t := by
    have h₀ : 0<t := hu.trans_le ((uIcc_of_le huv ▸ ht).1)
    convert (hasDerivAt_rpow_const (p:=-a) (Or.inl h₀.ne')).div_const (-a) using 1
    field_simp [ha.ne']
    <;> ring
  have HC : ContinuousOn (fun t : ℝ=>t^(-a-1)) (uIcc u v) :=
    continuousOn_id.rpow_const (fun t ht=>Or.inl (hu.trans_le ((uIcc_of_le huv ▸ ht).1)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H HC.intervalIntegrable]
  ring

/-- Quantitative convergence from a measurable integrably decaying
derivative off a countable set, without any improper-integral import. -/
theorem pratt_label_renewal_primitive_limit (J D : ℝ→ℝ) (A a K : ℝ)
    (hA : 0<A) (ha : 0<a) (hK : 0≤K) (hD : Measurable D)
    (hJ : ContinuousOn J (Ici A)) (S : Set ℝ) (hS : S.Countable)
    (hderiv : ∀ u∈Ioi A\S,HasDerivAt J (D u) u)
    (hbound : ∀ u∈Ioi A, |D u|≤K*u^(-a-1)) :
    ∃ c : ℝ,∀ u≥A,|J u-c|≤(K/a)*u^(-a) := by
  have hPair (u v : ℝ) (hu : A≤u) (huv : u≤v) :
      |J v-J u|≤(K/a)*u^(-a) := by
    have hu₀ := hA.trans_le hu
    have HC : ContinuousOn (fun t : ℝ=>K*t^(-a-1)) (uIcc u v) :=
      continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht=>
        Or.inl (hu₀.trans_le ((uIcc_of_le huv ▸ ht).1)).ne'))
    have HI : IntervalIntegrable (fun t : ℝ=>K*t^(-a-1)) volume u v := HC.intervalIntegrable
    have hM : IntegrableOn D (Ioc u v) := by
      apply Integrable.mono' HI.1 hD.aestronglyMeasurable
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ (fun t ht=>by rw [Real.norm_eq_abs]; exact hbound t (hu.trans_lt ht.1))
    have H := integral_eq_of_hasDerivWithinAt_off_countable_of_le J D huv hS
      (hJ.mono (fun t ht=>hu.trans ht.1)) (fun t ht=>hderiv t ⟨hu.trans_lt ht.1.1,ht.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr hM)
    rw [←H,intervalIntegral.integral_of_le huv]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (setIntegral_mono_on hM.abs HI.1 measurableSet_Ioc
      (fun t ht=>hbound t (hu.trans_lt ht.1))).trans ?_
    rw [←intervalIntegral.integral_of_le huv,intervalIntegral.integral_const_mul,
      pratt_label_integral_power_tail_finite a u v ha hu₀ huv]
    have HH := mul_nonneg (div_nonneg hK ha.le) (Real.rpow_nonneg (hu₀.trans_le huv).le (-a))
    linarith only [HH,show K*((u^(-a)-v^(-a))/a)=
      (K/a)*u^(-a)-(K/a)*v^(-a) by ring]
  let Q (n : ℕ) := J (max A (n:ℝ))
  have hT := (tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hSml : Tendsto (fun n : ℕ=>(K/a)*(n:ℝ)^(-a)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using hT.const_mul (K/a)
  have hC : CauchySeq Q := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩:=eventually_atTop.mp ((tendsto_order.mp hSml).2 ε hε)
    refine ⟨max N 1,?_⟩
    intro n hn m hm
    have hnN := (le_max_left N 1).trans hn
    have hmN := (le_max_left N 1).trans hm
    have hn1 := (le_max_right N 1).trans hn
    have hm1 := (le_max_right N 1).trans hm
    rcases le_total n m with hnm | hmn
    · have HM : max A (n:ℝ)≤max A (m:ℝ) := max_le_max_left _ (by exact_mod_cast hnm)
      have HR : (max A (n:ℝ))^(-a)≤(n:ℝ)^(-a) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn1) (le_max_right _ _) (by linarith)
      rw [Real.dist_eq,abs_sub_comm]
      exact ((hPair _ _ (le_max_left _ _) HM).trans
        (mul_le_mul_of_nonneg_left HR (div_nonneg hK ha.le))).trans_lt (hN n hnN)
    · have HM : max A (m:ℝ)≤max A (n:ℝ) := max_le_max_left _ (by exact_mod_cast hmn)
      have HR : (max A (m:ℝ))^(-a)≤(m:ℝ)^(-a) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm1) (le_max_right _ _) (by linarith)
      rw [Real.dist_eq]
      exact ((hPair _ _ (le_max_left _ _) HM).trans
        (mul_le_mul_of_nonneg_left HR (div_nonneg hK ha.le))).trans_lt (hN m hmN)
  obtain ⟨c,hc⟩:=cauchySeq_tendsto_of_complete hC
  refine ⟨c,?_⟩
  intro u hu
  rw [abs_sub_comm]
  apply le_of_tendsto (show Tendsto (fun n=>|Q n-J u|) atTop (𝓝 |c-J u|) from
    (hc.sub tendsto_const_nhds).abs)
  have HN := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop u)
  filter_upwards [HN] with n hn
  exact hPair u _ hu (hn.trans (le_max_right _ _))

#print axioms pratt_label_renewal_primitive_limit
end
end Pratt
