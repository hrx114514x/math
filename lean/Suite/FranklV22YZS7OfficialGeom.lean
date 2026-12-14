import Suite.FranklV22YZS7NormalizedCells
namespace FranklV22YZS7OfficialGeom
open Real Set FranklV22YZS7Ledger FranklV22YZAdaptiveSecondTier
set_option maxRecDepth 100000 in
theorem parameter_range_replay : (officialParams.all (fun z=>decide (0≤z ∧ z≤1)))=true := by
  native_decide
def left_denominator_check (p : PlaneTile) : Bool :=
  decide (0≤sqrtU (1-p.left) ∧ 1-p.left≤(sqrtU (1-p.left))^2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_all_left_denominators :
    (officialMixed.all (fun v=>v.2.all left_denominator_check))=true := by native_decide
theorem parameter_indexed (j : ℕ) (hJ : j≤officialParams.length) (h0 : j≠0) :
    (officialParams[j-1]!:ℝ)∈Icc (0:ℝ) 1 := by
  have J : j-1<officialParams.length := by omega
  have M : officialParams[j-1]!∈officialParams := by
    rw [getElem!_pos officialParams (j-1) J]
    exact List.getElem_mem J
  obtain ⟨A,B⟩ := of_decide_eq_true (List.all_eq_true.mp parameter_range_replay _ M)
  exact ⟨Rat.cast_nonneg.mpr A,by exact_mod_cast B⟩
#print axioms exact_all_left_denominators
#print axioms parameter_indexed
end FranklV22YZS7OfficialGeom
