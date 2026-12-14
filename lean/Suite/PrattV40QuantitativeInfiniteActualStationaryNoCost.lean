import Suite.PrattV40QuantitativeInfiniteActualStationaryEnd

namespace QuantitativePratt
open Classical
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem source_infinite_finite_log_implies_support (b : SourceInfiniteState)
    (h : sourceInfiniteLogD b<⊤) :
    ∃ P : Finset ℕ, (∀ p∈P,p.Prime) ∧ sourceInfiniteSupportedAt P b := by
  let e := ENNReal.ofReal (Real.log (2:ℝ))
  have he : e≠0 := (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'
  have ht := ENNReal.finite_const_le_of_tsum_ne_top h.ne he
  let S : Set SourcePrimeIndex := {p | e ≤ (if b p=1 then ENNReal.ofReal (Real.log (p.val:ℝ)) else 0)}
  have hS : S.Finite := ht
  refine ⟨hS.toFinset.image Subtype.val, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q,hq,rfl⟩
    exact q.property
  · intro p hp
    apply Finset.mem_image.mpr
    refine ⟨p,hS.mem_toFinset.mpr ?_,rfl⟩
    change e ≤ if b p=1 then ENNReal.ofReal (Real.log (p.val:ℝ)) else 0
    rw [if_pos hp]
    exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by norm_num)
      (by exact_mod_cast p.property.two_le))

/-- Finite stationary log-cost forces finite prime support a.e.; it need not
be assumed separately. Measurability of the log-cost is the only added
measure-theoretic premise. -/
theorem source_no_stationary_finite_log_cost
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (state₀ : Ω→SourceInfiniteState) (m : ℕ→Ω→ℕ)
    (hMeas : ∀ n (f : List ℕ→ℝ≥0∞),Measurable (fun ω=>f (sourceTrajectoryWord m n ω)))
    (hStat : ∀ i, (∫⁻ ω,ENNReal.ofReal (Real.log (m i ω:ℝ)) ∂μ)=
      ∫⁻ ω,ENNReal.ofReal (Real.log (m 0 ω:ℝ)) ∂μ)
    (hLaw : ∀ n (f : List ℕ→ℝ≥0∞),
      (∫⁻ ω,f (sourceTrajectoryWord m n ω) ∂μ)=
      ∫⁻ ω,(∑' t : SourceInfiniteHistory n (state₀ ω),
        sourceInfiniteWordProbability (sourceInfiniteWord n (state₀ ω) t)*
          f (sourceInfiniteWord n (state₀ ω) t)) ∂μ)
    (hCostMeas : AEMeasurable (fun ω=>sourceInfiniteLogD (state₀ ω)) μ)
    (hCost : (∫⁻ ω,sourceInfiniteLogD (state₀ ω) ∂μ)<⊤) : False := by
  apply source_no_finite_cost_infinite_stationary μ state₀ m _ hMeas hStat hLaw hCost
  filter_upwards [ae_lt_top' hCostMeas hCost.ne] with ω hω
  exact source_infinite_finite_log_implies_support _ hω

#print axioms source_no_stationary_finite_log_cost

end
end QuantitativePratt
