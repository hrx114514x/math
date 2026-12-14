import Suite.PrattResumeLabelWalkExpected
import Suite.PrattResumeLabelWalkTerminalTransfer

namespace Pratt
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2600000

def prattWalkLogLog (q : ℕ) : ℝ := Real.log (Real.log (q:ℝ))

def prattWalkDifference (c : ℕ→ℝ) (q N : ℕ) (U : ℕ→ℝ) : ℝ :=
  prattWalkLogLog (prattWalkLabel c q N U)-∑ j∈Finset.range N,prattWalkExponential j U

theorem pratt_walk_expected_abs_to_integrable_sum (c : ℕ→ℝ) (q : ℕ)
    (hM : ∀ n,Measurable (prattWalkError c q n))
    (hSum : (∑' n,∫⁻ U,ENNReal.ofReal |prattWalkError c q n U| ∂prattWalkUniformProduct)<⊤) :
    (∀ n,Integrable (prattWalkError c q n) prattWalkUniformProduct) ∧
      Summable (fun n=>∫ U,‖prattWalkError c q n U‖ ∂prattWalkUniformProduct) := by
  let f := prattWalkError c q
  let μ := prattWalkUniformProduct
  let I (n : ℕ) := ∫⁻ U,ENNReal.ofReal |f n U| ∂μ
  have hf (n : ℕ) : Integrable (f n) μ := by
    refine ⟨(hM n).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs] using (ENNReal.le_tsum n).trans_lt hSum
  have hI (n : ℕ) : (I n).toReal=∫ U,‖f n U‖ ∂μ := by
    unfold I
    simp_rw [←Real.norm_eq_abs]
    rw [←ofReal_integral_eq_lintegral_ofReal (hf n).norm (Eventually.of_forall (fun U=>norm_nonneg (f n U))),
      ENNReal.toReal_ofReal (integral_nonneg (fun U=>norm_nonneg (f n U)))]
  exact ⟨hf,(ENNReal.summable_toReal hSum.ne).congr hI⟩

/-- The actual independently sampled quantile walk, with exact prime
cylinder law, independent unit exponential increments, finite total
expected absolute error, and convergence almost surely and in L¹. -/
theorem pratt_labels_walk_source (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ, (∀ r,r.Prime→0<c r) ∧
      (∀ r,Tendsto (fun u=>prattLabelMass u r) atTop (𝓝 (c r))) ∧
      iIndepFun prattWalkExponential prattWalkUniformProduct ∧
      (∀ n t,0≤t → prattWalkUniformProduct {U : ℕ→ℝ | t<prattWalkExponential n U}
        =ENNReal.ofReal (Real.exp (-t))) ∧
      (∀ᵐ U ∂prattWalkUniformProduct,∀ n,0≤prattWalkExponential n U) ∧
      ∀ q : ℕ,q.Prime →
        (∀ w : List ℕ,prattWalkUniformProduct {U : ℕ→ℝ | prattWalkWord c w.length q U=w}
          = if prattLabelUpWord q w then ENNReal.ofReal (prattLabelUpWordProbability c q w) else 0) ∧
        (∑' n,∫⁻ U,ENNReal.ofReal |prattWalkError c q n U| ∂prattWalkUniformProduct)<⊤ ∧
        (∫ U, ∑' n,|prattWalkError c q n U| ∂prattWalkUniformProduct)
          = (∑' n,∫ U,|prattWalkError c q n U| ∂prattWalkUniformProduct) ∧
        ∃ L : (ℕ→ℝ)→ℝ, Integrable L prattWalkUniformProduct ∧
          (∀ᵐ U ∂prattWalkUniformProduct,Tendsto (fun N=>prattWalkDifference c q N U) atTop (𝓝 (L U))) ∧
          Tendsto (fun N : ℕ=>∫ U,|prattWalkDifference c q N U-L U|
            ∂prattWalkUniformProduct) atTop (𝓝 0) := by
  obtain ⟨c,_,_,hc,hTc,hP⟩:=pratt_labels_positive_balance_kernel H
  obtain ⟨c',_,hTc',hB⟩:=pratt_labels_quantile_word_budget_source H
  have hEq : c'=c := funext (fun q=>tendsto_nhds_unique (hTc' q) (hTc q))
  subst c'
  have h₀ (q : ℕ) (hq : q.Prime) : ∀ r,0≤prattLabelUpwardKernel c q r := (hP q hq).1
  have hS (q : ℕ) (hq : q.Prime) : HasSum (prattLabelUpwardKernel c q) 1 := by
    rw [←(hP q hq).2.2.2]
    exact (hP q hq).2.2.1.hasSum
  have hEdge (q : ℕ) (hq : q.Prime) (r : ℕ) (hr : prattLabelUpwardKernel c q r≠0) :
      q∈children r ∧ r.Prime := by
    refine ⟨?_,((hP q hq).2.1 r hr).1⟩
    by_contra hn
    exact hr (if_neg hn)
  have he₀ : ∀ᵐ U ∂prattWalkUniformProduct,∀ n,0≤prattWalkExponential n U := by
    filter_upwards [pratt_walk_uniform_ae] with U hU
    intro n
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith [(hU n).2]) (by linarith [(hU n).1]))
  refine ⟨c,hc,hTc,pratt_walk_exponential_independent,pratt_walk_exponential_tail,he₀,?_⟩
  intro q hq
  have hE := pratt_walk_expected_absolute_errors_summable c h₀ hS hEdge q hq (hB q hq)
  obtain ⟨hI,hSI⟩ := pratt_walk_expected_abs_to_integrable_sum c q
    (fun n=>pratt_walk_real_error_measurable c h₀ hS q n) hE
  let τ (n : ℕ) (U : ℕ→ℝ) := prattWalkLogLog (prattWalkLabel c q n U)
  have hτ₀ : Integrable (τ 0) prattWalkUniformProduct := integrable_const (prattWalkLogLog q)
  refine ⟨?_,hE,?_⟩
  · intro w
    by_cases hw : prattLabelUpWord q w
    · rw [if_pos hw]
      exact pratt_walk_valid_cylinder_probability c h₀ hS q hq w hw
    · rw [if_neg hw]
      have hAE : ∀ᵐ U ∂prattWalkUniformProduct, prattWalkWord c w.length q U≠w := by
        filter_upwards [pratt_walk_uniform_ae] with U hU
        intro hW
        have h := pratt_walk_word_is_up c h₀ hS hEdge w.length q hq U hU
        exact hw (hW ▸ h)
      simpa only [ae_iff,not_not] using hAE
  · simpa only [Real.norm_eq_abs] using
      pratt_walk_transfer_absolute_error prattWalkUniformProduct τ prattWalkExponential hτ₀ hI hSI

#print axioms pratt_labels_walk_source
end
end Pratt
