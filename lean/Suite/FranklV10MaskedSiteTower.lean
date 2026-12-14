import Suite.FranklV10MaskedTraceProduct
import Suite.FranklV10MaskedCoarsenTower
import Suite.FranklV10MaskedTower

namespace FranklV10MaskedSiteTower
open Finset Set FranklV10MaskedConcreteChain FranklV10MaskedCoarsen FranklV10MaskedCoarsenTower
open FranklV10MaskedTraceProduct FranklV10MaskedTower
noncomputable section
variable {V : Type*}

local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

def fullForecast (T : Finset V) (q : V→ℝ) (y : V→ℕ→Bool) (k : ℕ) (w : V) : ℝ :=
  fiberMass (T.filter (fun w => y w k=true)) q (trace y k) (trace y k w) /
    fiberMass T q (trace y k) (trace y k w)

theorem fullForecast_unit (T : Finset V) (q : V→ℝ) (y : V→ℕ→Bool) (k : ℕ) (w : V)
    (hq : ∀ w∈T,0≤q w) : fullForecast T q y k w∈Icc (0:ℝ) 1 := by
  unfold fullForecast
  exact posterior_unit (mass_nonneg _ _ _ _ hq)
    (mass_nonneg _ _ _ _ (fun u hu => hq u (mem_filter.mp hu).1))
    (mass_mono _ _ _ _ _ hq (filter_subset _ _))

/-- The actual posterior of a masked second prefix is exactly the
mean of the full-history forecast over its observed cell. -/
theorem mask_actual_tower (T : Finset V) (q : V→ℝ) (y : V→ℕ→Bool) (k : ℕ)
    (a b : History k) (hq : ∀ w∈T,0≤q w) :
    let obs := fun w => zipHistory k a (trace y k w)
    let U := T.filter (fun w => obs w=b)
    let F := fun w => fullForecast T q y k w
    (∑ w∈U,q w)=fiberMass T q obs b ∧
    (∑ w∈U,q w*F w)=fiberMass (T.filter (fun u => y u k=true)) q obs b := by
  dsimp only
  constructor
  · rfl
  · exact coarse_success_from_fine T q (trace y k) (zipHistory k a) (fun w => y w k) b hq

end
end FranklV10MaskedSiteTower
#print axioms FranklV10MaskedSiteTower.mask_actual_tower
