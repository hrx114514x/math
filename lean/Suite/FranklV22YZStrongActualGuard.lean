import Suite.FranklV22YZActualSecondPlane
import Suite.FranklV22YZSecondTierBreakpointsAttained
import Suite.FranklV22YZStrongInteriorAll
namespace FranklV22YZActualSecondPlane
open Real Set FranklV22YZAdaptiveSecondTier FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
theorem real_original_plane_margin_atten (p : Plane) (hp : p∈officialPackedRows)
    (M : ℝ) (hM : (0.00000040:ℝ)≤M)
    (hcut : ∀ t∈rowCuts p, M<actualScore (coefficients p t) (t:ℝ))
    (hband : ∀ l r : ℚ, (l,r)∈rowBands p → ∀ x : ℝ, (l:ℝ)≤x → x≤(r:ℝ) →
      M<actualScore (coefficients p ((l+r)/2)) x)
    (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    M<realPlane p x := by
  classical
  rcases entire_source_plane_from_bands p hp
    (fun l r h x a b=>hM.trans_lt (hband l r h x a b)) x hx with
    ⟨t,ht,rfl,hs⟩ | ⟨l,r,hr,hlx,hxr,hs,hT⟩
  · rw [real_at_cut]
    exact hcut t ht
  · unfold realPlane
    rw [coefficientsAt_congr p ((l+r)/2) _ _ (fun t ht=>(hT t ht).2) (fun t ht=>(hT t ht).1)]
    exact hband l r hr x hlx hxr
#print axioms real_original_plane_margin_atten
end FranklV22YZActualSecondPlane

namespace FranklV22YZActualSecondPlane
open Real Set FranklV22YZAdaptiveSecondTier FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
set_option maxHeartbeats 4000000 in
theorem verified_strong_all_original_real (p : Plane) (hp : p∈officialPackedRows)
    (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : (0.000000452169:ℝ)<realPlane p x := by
  refine real_original_plane_margin_atten p hp _ (by norm_num) (actual_breakpoint_attained p hp) ?_ x hx
  have H : FranklV22YZStrongEndpointRepair.rowRepair 34 p=true :=
    List.all_eq_true.mp FranklV22YZStrongEndpointRepair.all_135_attained p hp
  exact FranklV22YZStrongEndpointRepair.strong_row_band 34 p H
#print axioms verified_strong_all_original_real
end FranklV22YZActualSecondPlane

