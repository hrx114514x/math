import Suite.PrattResumeLabelAbsoluteErrorConvergence

namespace Pratt
open MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section

def prattWalkDiscrepancy {Ω : Type*} (τ E : ℕ→Ω→ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  τ (j+1) ω-τ j ω-E j ω

theorem pratt_walk_discrepancy_telescope {Ω : Type*} (τ E : ℕ→Ω→ℝ) (ω : Ω) (N : ℕ) :
    τ N ω-(∑ j∈Finset.range N,E j ω)=τ 0 ω+(∑ j∈Finset.range N,prattWalkDiscrepancy τ E j ω) := by
  induction N with
  | zero=>simp
  | succ N ih=>
    simp only [Finset.sum_range_succ,prattWalkDiscrepancy] at ih ⊢
    linarith only [ih]

/-- The final source walk convergence once the genuine expected
per-step absolute errors are summable. E j here is the author's
E_(j+1). This preserves the actual initial state in the limit. -/
theorem pratt_walk_transfer_absolute_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (τ E : ℕ→Ω→ℝ) (h0 : Integrable (τ 0) μ)
    (hI : ∀ j, Integrable (prattWalkDiscrepancy τ E j) μ)
    (hS : Summable (fun j=>∫ ω,‖prattWalkDiscrepancy τ E j ω‖ ∂μ)) :
    (∫ ω, ∑' j,‖prattWalkDiscrepancy τ E j ω‖ ∂μ)
        = ∑' j, ∫ ω,‖prattWalkDiscrepancy τ E j ω‖ ∂μ ∧
    ∃ L : Ω→ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun N : ℕ=>τ N ω-(∑ j∈Finset.range N,E j ω)) atTop (𝓝 (L ω))) ∧
      Tendsto (fun N : ℕ=>∫ ω,‖(τ N ω-(∑ j∈Finset.range N,E j ω))-L ω‖ ∂μ) atTop (𝓝 0) := by
  let D := prattWalkDiscrepancy τ E
  obtain ⟨aE,gI,c⟩:=pratt_label_absolute_error_converges μ D hI hS
  have T : (∑' j, ∫ ω,‖D j ω‖ ∂μ) = ∫ ω,∑' j,‖D j ω‖ ∂μ :=
    integral_tsum_of_summable_integral_norm (fun j=>(hI j).norm)
      (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hS)
  let L (ω : Ω) := τ 0 ω+(∑' j,D j ω)
  refine ⟨T.symm,L,h0.add gI,?_,?_⟩
  · filter_upwards [aE] with ω h
    exact (tendsto_const_nhds.add h.2).congr (fun N=>(pratt_walk_discrepancy_telescope τ E ω N).symm)
  · convert c using 1
    ext N
    apply integral_congr_ae
    filter_upwards with ω
    rw [pratt_walk_discrepancy_telescope]
    congr 1
    dsimp [L,D]
    ring

#print axioms pratt_walk_discrepancy_telescope
#print axioms pratt_walk_transfer_absolute_error
end
end Pratt
