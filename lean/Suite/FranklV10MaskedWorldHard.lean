import Suite.FranklV10MaskedWorld
import Suite.FranklV10MaskedLossOrder

namespace FranklV10MaskedWorldHard
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedWorld FranklV10MaskedLossOrder
open FranklV10MaskedCoarsenTower
noncomputable section
variable {U V : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (FranklV10MaskedConcreteChain.History k) := Classical.decEq _

def hardLoss (X : Words U) (Y : Words V) (n : ℕ) (a : ℝ) :=
  ∑ j : Cell n,outer X Y j*xForecast X j*(if xForecast X j<a then log 2 else 0)

theorem outer_nonneg (X : Words U) (Y : Words V) {n : ℕ} (j : Cell n) : 0≤outer X Y j :=
  mul_nonneg (mass_nonneg _ _ _ _ X.nn)
    (sum_nonneg (fun v hv => Y.nn v (atom_support Y j hv)))

theorem forecast_unit (X : Words U) {n : ℕ} (j : Cell n) : xForecast X j∈Icc (0:ℝ) 1 := by
  unfold xForecast leftMass
  exact FranklV10MaskedTower.posterior_unit (mass_nonneg _ _ _ _ X.nn)
    (mass_nonneg _ _ _ _ (fun u hu => X.nn u (mem_filter.mp hu).1))
    (mass_mono _ _ _ _ _ X.nn (filter_subset _ _))

/-- Exact hard-cutoff version for concrete independent binary word laws. -/
theorem actual_masked_entropy_hard (X : Words U) (Y : Words V) (n : ℕ) {a b : ℝ}
    (ha : 0≤a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) :
    base X Y n + maskC a b*max (gain X Y n-tail X Y n b-hardLoss X Y n a) 0≤outEntropy X Y n := by
  have hL : softLoss X Y n a b≤hardLoss X Y n a :=
    weighted_smooth_loss_le_hard univ (outer X Y) (xForecast X) ha' hb.le hb'
      (fun j _ => outer_nonneg X Y j) (fun j _ => (forecast_unit X j).1) (fun j _ => (forecast_unit X j).2)
  apply le_trans _ (actual_masked_entropy_smooth X Y n ha ha' hb hb')
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_left hL _))
    (maskC_nonneg ha ha' hb.le hb')

end
end FranklV10MaskedWorldHard
#print axioms FranklV10MaskedWorldHard.actual_masked_entropy_hard
