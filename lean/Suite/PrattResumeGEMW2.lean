import Suite.PrattResumeGEMCouplingExact
import Suite.PrattResumeBinaryW2
namespace Pratt
open MeasureTheory Set
noncomputable section

theorem pratt_gem_squared_W₂_contracts (m n : Measure ℝ)
    [IsProbabilityMeasure m] [IsProbabilityMeasure n] (h : PrattCenteredLaw m) (g : PrattCenteredLaw n) :
    prattSquaredW₂ (prattGEMLawStep m) (prattGEMLawStep n) ≤ (1/2)*prattSquaredW₂ m n := by
  let c : ℝ := 1/2
  have cp : 0<c := by norm_num [c]
  change prattSquaredW₂ _ _ ≤ c* sInf (prattQuadraticCouplingCosts m n)
  rw [mul_comm c]
  apply (div_le_iff₀ cp).mp
  apply le_csInf (pratt_costs_nonempty m n h g)
  rintro r ⟨η,hη,e1,e2,_,rfl⟩
  letI := hη
  have a1 := pratt_gem_couple_first η
  have a2 := pratt_gem_couple_second η
  haveI : IsProbabilityMeasure (η.map Prod.fst) := isProbabilityMeasure_map measurable_fst.aemeasurable
  haveI : IsProbabilityMeasure (η.map Prod.snd) := isProbabilityMeasure_map measurable_snd.aemeasurable
  have r1 := a1.trans (prattGEMLawStep_eq_of_eq _ _ e1)
  have r2 := a2.trans (prattGEMLawStep_eq_of_eq _ _ e2)
  have q := pratt_gem_coupled_step_cost_exact η (e1.symm ▸ h) (e2.symm ▸ g)
  have mem : prattCouplingCost (prattGEMCoupleStep η) ∈
      prattQuadraticCouplingCosts (prattGEMLawStep m) (prattGEMLawStep n) :=
    ⟨_,inferInstance,r1,r2,q.1,rfl⟩
  apply (div_le_iff₀ cp).mpr
  change sInf (prattQuadraticCouplingCosts _ _) ≤ _
  calc
    _ ≤ _ := csInf_le (pratt_costs_bddBelow _ _) mem
    _ = _ := q.2.trans (mul_comm _ _)

#print axioms pratt_gem_squared_W₂_contracts
end
end Pratt
