import Suite.PrattResumeIteratesMertensReciprocalLimit
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Pratt
open Filter Set MeasureTheory
open scoped Topology BigOperators Classical
noncomputable section

theorem pratt_mertens_prime_reciprocal_measurable : Measurable prattMertensPrimeReciprocal := by
  exact (measurable_of_countable (fun N : ℕ=>
    ∑ p∈(Finset.Icc 1 N).filter Nat.Prime,1/(p:ℝ))).comp
      Real.continuous_exp.measurable.nat_floor

theorem pratt_mertens_prime_reciprocal_nonneg (t : ℝ) :
    0≤prattMertensPrimeReciprocal t := Finset.sum_nonneg fun _ _=>by positivity

theorem pratt_mertens_prime_reciprocal_mono : Monotone prattMertensPrimeReciprocal := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>by positivity)
  exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right
    (Nat.floor_mono (Real.exp_le_exp.mpr hab)))

/-- The actual reciprocal-prime residual survives the exponential
kernel scale change as the same constant. The only analytic input is
integrability of the simple exponential log moment, proved separately. -/
theorem pratt_mertens_abel_residual_limit_and_integrability (B : ℝ)
    (hB : Tendsto prattMertensReciprocalResidual atTop (𝓝 B))
    (herr : ∀ a : ℝ, 1≤a → |prattMertensReciprocalResidual a-B|≤2*prattLabelMertensError/a)
    (hExp : IntegrableOn (fun u : ℝ=>Real.exp (-u)) (Ioi 0))
    (hMass : (∫ u : ℝ in Ioi 0,Real.exp (-u))=1)
    (hlog : IntegrableOn (fun u : ℝ=>Real.log u * Real.exp (-u)) (Ioi 0)) :
    Tendsto (fun s : ℝ=>∫ u : ℝ in Ioi 0, Real.exp (-u)*prattMertensReciprocalResidual (u/s))
      (𝓝[>] 0) (𝓝 B) ∧
    ∀ᶠ s : ℝ in 𝓝[>] 0, IntegrableOn
      (fun u : ℝ=>Real.exp (-u)*prattMertensReciprocalResidual (u/s)) (Ioi 0) := by
  let F (s u : ℝ) := Real.exp (-u)*prattMertensReciprocalResidual (u/s)
  let f (u : ℝ) := Real.exp (-u)*B
  let M := |B|+2*prattLabelMertensError+prattMertensPrimeReciprocal 1
  let bound (u : ℝ) := M * Real.exp (-u) + |Real.log u| * Real.exp (-u)
  have D0 := pratt_label_mertens_error_nonneg
  have P0 := pratt_mertens_prime_reciprocal_nonneg 1
  have measR : Measurable prattMertensReciprocalResidual :=
    pratt_mertens_prime_reciprocal_measurable.sub Real.measurable_log
  have Fn (s : ℝ) : Measurable (F s) := by
    apply (Real.continuous_exp.comp continuous_neg).measurable.mul
    exact measR.comp (measurable_id.div_const s)
  have hdom : IntegrableOn bound (Ioi 0) := by
    have H : IntegrableOn (fun u : ℝ=>|Real.log u| * Real.exp (-u)) (Ioi 0) := by
      simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le] using hlog.norm
    exact (hExp.const_mul M).add H
  have hBound : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᵐ u ∂volume.restrict (Ioi 0), ‖F s u‖≤bound u := by
    have E : ∀ᶠ s : ℝ in 𝓝[>] 0, s<1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [eventually_mem_nhdsWithin,E] with s s0 s1
    change 0<s at s0
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with u hu
    change 0<u at hu
    let v := u/s
    have v0 : 0<v := div_pos hu s0
    have uv : u≤v := (le_div_iff₀ s0).mpr (by nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr s1.le)])
    have hres : |prattMertensReciprocalResidual v|≤M+|Real.log u| := by
      by_cases hv : 1≤v
      · have He := herr v hv
        have Hs : |prattMertensReciprocalResidual v|≤
            |prattMertensReciprocalResidual v-B|+|B| := by
          simpa only [sub_add_cancel] using abs_add_le (prattMertensReciprocalResidual v-B) B
        have N : 2*prattLabelMertensError/v≤2*prattLabelMertensError := by
          have F := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ)≤2) D0) zero_lt_one hv
          simpa only [div_one] using F
        dsimp [M]
        linarith only [Hs,He,N,P0,abs_nonneg (Real.log u)]
      · have lv : Real.log v≤0 := Real.log_nonpos v0.le (le_of_not_ge hv)
        have pu : prattMertensPrimeReciprocal v≤prattMertensPrimeReciprocal 1 :=
          pratt_mertens_prime_reciprocal_mono (le_of_not_ge hv)
        have lu := Real.log_le_log hu uv
        have lp := neg_le_abs (Real.log u)
        have pv := pratt_mertens_prime_reciprocal_nonneg v
        unfold prattMertensReciprocalResidual
        rw [abs_of_nonneg (sub_nonneg.mpr (lv.trans pv))]
        dsimp [M]
        linarith only [pu,lu,lp,abs_nonneg B,D0]
    change ‖Real.exp (-u)*prattMertensReciprocalResidual v‖≤bound u
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have H := mul_le_mul_of_nonneg_left hres (Real.exp_pos (-u)).le
    dsimp [bound]
    nlinarith only [H]
  have hlimit : Tendsto (fun s=>∫ u : ℝ in Ioi 0,F s u) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ in Ioi 0,f u)) := by
    apply tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall (fun s=>(Fn s).aestronglyMeasurable)) hBound hdom
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with u hu
    change 0<u at hu
    have R : Tendsto (fun s : ℝ=>u/s) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hu
    exact tendsto_const_nhds.mul (hB.comp R)
  have E : (∫ u : ℝ in Ioi 0,f u)=B := by
    change (∫ u : ℝ in Ioi 0,Real.exp (-u)*B)=B
    rw [integral_mul_const,hMass,one_mul]
  refine ⟨by simpa only [E,F] using hlimit,?_⟩
  filter_upwards [hBound] with s hb
  exact hdom.mono' (Fn s).aestronglyMeasurable hb

#print axioms pratt_mertens_prime_reciprocal_measurable
#print axioms pratt_mertens_abel_residual_limit_and_integrability
end
end Pratt
