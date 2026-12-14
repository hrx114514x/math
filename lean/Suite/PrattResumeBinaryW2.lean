import Suite.PrattResumeBinaryLawCoupling
namespace Pratt
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 900000

def prattQuadraticCouplingCosts (m n : Measure ℝ) : Set ℝ :=
  {r | ∃ η : Measure (ℝ×ℝ), IsProbabilityMeasure η ∧ η.map Prod.fst=m ∧ η.map Prod.snd=n ∧
    Integrable (fun x=>(x.1-x.2)^2) η ∧ r=prattCouplingCost η}

def prattSquaredW₂ (m n : Measure ℝ) : ℝ := sInf (prattQuadraticCouplingCosts m n)

theorem pratt_binary_law_step_preserves_centered_moments (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : PrattCenteredLaw μ) : PrattCenteredLaw (prattBinaryLawStep μ) := by
  obtain ⟨i,j,z,_⟩ := pratt_binary_model_variance_recursion μ id h.1 h.2.1 h.2.2
  have hm := prattModelT_measurable (f:=id) measurable_id
  refine ⟨?_,?_,?_⟩
  · exact (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable hm.aemeasurable).2 i
  · exact (integrable_map_measure (continuous_id.pow 2).stronglyMeasurable.aestronglyMeasurable
      hm.aemeasurable).2 j
  · change (∫ x,x ∂((prattBinaryUnitUniform.prod (μ.prod μ)).map (prattModelT id)))=0
    exact (integral_map hm.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).trans z

theorem pratt_costs_bddBelow (m n : Measure ℝ) : BddBelow (prattQuadraticCouplingCosts m n) := by
  refine ⟨0,?_⟩
  rintro r ⟨η,_,_,_,_,rfl⟩
  exact integral_nonneg (fun _=>sq_nonneg _)

theorem pratt_costs_nonempty (m n : Measure ℝ) [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (h : PrattCenteredLaw m) (g : PrattCenteredLaw n) : (prattQuadraticCouplingCosts m n).Nonempty := by
  let η := m.prod n
  have e1 : η.map Prod.fst=m := by simp [η]
  have e2 : η.map Prod.snd=n := by simp [η]
  have hq := (pratt_centered_coupling_integrable η (e1.symm ▸ h) (e2.symm ▸ g)).2.1
  exact ⟨_,η,inferInstance,e1,e2,hq,rfl⟩

/-- The genuine squared quadratic-cost infimum over all couplings
contracts by 2/3. No optimal-coupling attainment assertion is needed. -/
theorem pratt_binary_squared_W₂_contracts (m n : Measure ℝ)
    [IsProbabilityMeasure m] [IsProbabilityMeasure n] (h : PrattCenteredLaw m) (g : PrattCenteredLaw n) :
    prattSquaredW₂ (prattBinaryLawStep m) (prattBinaryLawStep n) ≤ (2/3)*prattSquaredW₂ m n := by
  let c : ℝ := 2/3
  have cp : 0<c := by norm_num [c]
  change prattSquaredW₂ _ _ ≤ c* sInf (prattQuadraticCouplingCosts m n)
  rw [mul_comm c]
  apply (div_le_iff₀ cp).mp
  apply le_csInf (pratt_costs_nonempty m n h g)
  rintro r ⟨η,hη,e1,e2,_,rfl⟩
  letI := hη
  have a1 := pratt_binary_couple_first η
  have a2 := pratt_binary_couple_second η
  rw [e1] at a1
  rw [e2] at a2
  have mom1 := pratt_binary_law_step_preserves_centered_moments m h
  have mom2 := pratt_binary_law_step_preserves_centered_moments n g
  have i2 := (pratt_centered_coupling_integrable (prattBinaryCoupleStep η)
    (a1.symm ▸ mom1) (a2.symm ▸ mom2)).2.1
  have mem : prattCouplingCost (prattBinaryCoupleStep η) ∈
      prattQuadraticCouplingCosts (prattBinaryLawStep m) (prattBinaryLawStep n) :=
    ⟨_,inferInstance,a1,a2,i2,rfl⟩
  apply (div_le_iff₀ cp).mpr
  change sInf (prattQuadraticCouplingCosts _ _) ≤ _
  calc
    _ ≤ _ := csInf_le (pratt_costs_bddBelow _ _) mem
    _ = _ := (pratt_coupled_step_contracts_cost η (e1.symm ▸ h) (e2.symm ▸ g)).trans (mul_comm _ _)

#print axioms pratt_binary_squared_W₂_contracts
end
end Pratt
