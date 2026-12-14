import Suite.FranklV22YZSecondTierBreakpoints
namespace FranklV22YZSecondTierBreakpoints
open FranklV22YZSecondTierPlaneSigns FranklV22YZBreakpoints
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
theorem all_original_breakpoints_attained :
    officialPackedRows.all (fun p => (rowCuts p).all (fun x =>
      envs.any (fun v => decide (v.x=x ∧ 0.000000452169 < scoreLower v (coefficients p x))))) = true := by
  native_decide
theorem actual_breakpoint_attained (p : Plane) (hp : p∈officialPackedRows) (x : ℚ) (hx : x∈rowCuts p) :
    (0.000000452169:ℝ) < actualScore (coefficients p x) (x:ℝ) := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp all_original_breakpoints_attained p hp) x hx
  obtain ⟨v,hv,hT⟩ := List.any_eq_true.mp H
  obtain ⟨he,hp⟩ := of_decide_eq_true hT
  have hs := score_lower_real v (coefficients p x) (of_decide_eq_true (List.all_eq_true.mp all_envs_valid v hv))
  rw [he] at hs
  have ht : ((0.000000452169:ℚ):ℝ) < (scoreLower v (coefficients p x):ℝ) := Rat.cast_lt.mpr hp
  push_cast at ht
  exact ht.trans_le hs
end FranklV22YZSecondTierBreakpoints
#print axioms FranklV22YZSecondTierBreakpoints.actual_breakpoint_attained
