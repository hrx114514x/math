import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Pratt
open MeasureTheory Filter
open scoped Topology BigOperators ENNReal
noncomputable section

/-- Summable expected absolute discrepancies give absolute almost-sure
convergence and L¹ convergence to the same literal pointwise series.
The statement does not assume independence or a finite measure. -/
theorem pratt_label_absolute_error_converges {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ→Ω→ℝ) (hf : ∀ i,Integrable (f i) μ)
    (hSum : Summable (fun i=>∫ ω, ‖f i ω‖ ∂μ)) :
    (∀ᵐ ω ∂μ, Summable (fun i=>‖f i ω‖) ∧
      Tendsto (fun N : ℕ=>∑ i∈Finset.range N,f i ω) atTop (𝓝 (∑' i,f i ω))) ∧
    Integrable (fun ω=>∑' i,f i ω) μ ∧
    Tendsto (fun N : ℕ=>∫ ω, ‖(∑ i∈Finset.range N,f i ω)-(∑' i,f i ω)‖ ∂μ)
      atTop (𝓝 0) := by
  classical
  have fm (i : ℕ) : AEMeasurable (fun ω=>‖f i ω‖ₑ) μ := (hf i).aestronglyMeasurable.enorm
  have eNorm (i : ℕ) : ∫⁻ ω, ‖f i ω‖ₑ ∂μ = ‖∫ ω, ‖f i ω‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hf i).norm,ENNReal.coe_nnreal_eq,coe_nnnorm]
    let s := ∫ ω, ‖f i ω‖ ∂μ
    change ENNReal.ofReal s=ENNReal.ofReal ‖s‖
    have s0 : 0≤s := integral_nonneg (fun ω=>norm_nonneg (f i ω))
    rw [Real.norm_of_nonneg s0]
  have hFin : ∑' i,∫⁻ ω, ‖f i ω‖ₑ ∂μ ≠ ⊤ := by
    rw [funext eNorm]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hSum.abs)
  have boundFin : ∫⁻ ω, ∑' i,‖f i ω‖ₑ ∂μ ≠ ⊤ := by
    rwa [lintegral_tsum fm]
  have absSummable : ∀ᵐ ω ∂μ, Summable (fun i=>‖f i ω‖) := by
    refine (ae_lt_top' (AEMeasurable.ennreal_tsum fm) boundFin).mono ?_
    intro ω h
    change Summable (fun i=>(‖f i ω‖₊:ℝ))
    rw [←ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact h.ne
  have converge : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ=>∑ i∈Finset.range N,f i ω) atTop (𝓝 (∑' i,f i ω)) :=
    absSummable.mono (fun ω h=>h.of_norm.hasSum.tendsto_sum_nat)
  let F (N : ℕ) (ω : Ω) := ∑ i∈Finset.range N,f i ω
  let G (ω : Ω) := ∑' i,f i ω
  let B (ω : Ω) := ∑' i,‖f i ω‖
  have bm : AEStronglyMeasurable B μ := by
    change AEStronglyMeasurable (fun ω=>∑' i,(‖f i ω‖₊:ℝ)) μ
    simp_rw [←NNReal.coe_tsum]
    rw [aestronglyMeasurable_iff_aemeasurable]
    apply AEMeasurable.coe_nnreal_real
    exact AEMeasurable.nnreal_tsum (fun i=>(hf i).aestronglyMeasurable.nnnorm.aemeasurable)
  have bI : Integrable B μ := by
    refine ⟨bm,?_⟩
    change ∫⁻ ω, ‖B ω‖ₑ ∂μ < ⊤
    have eq : (∫⁻ ω, ‖B ω‖ₑ ∂μ)=(∫⁻ ω, ∑' i,‖f i ω‖ₑ ∂μ) := by
      apply lintegral_congr_ae
      filter_upwards [absSummable] with ω h
      change ‖∑' i,(‖f i ω‖₊:ℝ)‖ₑ=∑' i,‖f i ω‖ₑ
      rw [←NNReal.coe_tsum,enorm_eq_nnnorm,NNReal.nnnorm_eq]
      exact ENNReal.coe_tsum (NNReal.summable_coe.mp h)
    rw [eq]
    exact lt_top_iff_ne_top.mpr boundFin
  have fM (N : ℕ) : AEStronglyMeasurable (F N) μ :=
    (Finset.range N).aestronglyMeasurable_sum (fun i _=>(hf i).aestronglyMeasurable)
  have gM : AEStronglyMeasurable G μ := aestronglyMeasurable_of_tendsto_ae atTop fM converge
  have gB : ∀ᵐ ω ∂μ, ‖G ω‖≤B ω := absSummable.mono (fun _ h=>norm_tsum_le_tsum_norm h)
  have gI : Integrable G μ := bI.mono' gM gB
  refine ⟨absSummable.and converge,gI,?_⟩
  have twoB : Integrable (fun ω=>B ω+B ω) μ := bI.add bI
  let H (N : ℕ) (ω : Ω) := ‖F N ω-G ω‖
  have Hm (N : ℕ) : AEStronglyMeasurable (H N) μ := ((fM N).sub gM).norm
  have Hbd (N : ℕ) : ∀ᵐ ω ∂μ, ‖H N ω‖≤B ω+B ω := by
    filter_upwards [absSummable,gB] with ω h gb
    have fb : ‖F N ω‖≤B ω :=
      (norm_sum_le _ _).trans (h.sum_le_tsum _ (fun i _=>norm_nonneg (f i ω)))
    have A : ‖H N ω‖≤‖F N ω‖+‖G ω‖ := by
      change ‖‖F N ω-G ω‖‖≤_
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sub_le (F N ω) (G ω)
    exact A.trans (add_le_add fb gb)
  have Hlim : ∀ᵐ ω ∂μ,Tendsto (fun N=>H N ω) atTop (𝓝 ((fun _ : Ω=>(0:ℝ)) ω)) := by
    filter_upwards [converge] with ω h
    change Tendsto (fun N=>F N ω) atTop (𝓝 (G ω)) at h
    have C : Tendsto (fun _ : ℕ=>G ω) atTop (𝓝 (G ω)) := tendsto_const_nhds
    simpa only [H,sub_self,norm_zero] using (h.sub C).norm
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun ω=>B ω+B ω) Hm twoB Hbd Hlim

#print axioms pratt_label_absolute_error_converges
end
end Pratt
