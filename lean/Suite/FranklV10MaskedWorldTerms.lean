import Suite.FranklV10MaskedWorld

namespace FranklV10MaskedWorldTerms
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedCoarsen
open FranklV10MaskedTraceProduct FranklV10MaskedWorld FranklV10MaskedSiteTower FranklV10MaskedCoarsenTower
noncomputable section
variable {U V : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

theorem weighted_cell_eval (X : Words U) (Y : Words V) {n : ℕ} (j : Cell n) (f : ℝ→ℝ) :
    outer X Y j*(∑ v∈atomCell Y j,w Y j v*f (yForecast Y j v)) =
      leftMass X j*(∑ v∈atomCell Y j,Y.mass v*f (fullForecast Y.support Y.mass Y.bit j.1 v)) := by
  unfold outer
  rw [mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  by_cases hC : cellMass Y j=0
  · have hv₀ : Y.mass v=0 := by
      refine le_antisymm ((single_le_sum (fun u hu => Y.nn u (atom_support Y j hu)) hv).trans ?_)
        (Y.nn v (atom_support Y j hv))
      exact le_of_eq hC
    simp [hC,hv₀]
  · by_cases hv₀ : Y.mass v=0
    · simp [w,hv₀]
    · have hf : yForecast Y j v=fullForecast Y.support Y.mass Y.bit j.1 v := by
        unfold yForecast qCell
        field_simp
      rw [hf]
      unfold w
      field_simp

/-- The baseline ledger term is exactly the ordinary independent-input
one-step product expectation, flat over independent left histories and
right sample words. -/
theorem base_is_independent (X : Words U) (Y : Words V) (n : ℕ) :
    base X Y n =
      ∑ k : Fin n,∑ a : History k,
        let m := fiberMass X.support X.mass (trace X.bit k) a
        let x := fiberMass (X.support.filter (fun u => X.bit u k=true)) X.mass (trace X.bit k) a/m
        m*(∑ v∈Y.support,Y.mass v*bitEntropy (x*fullForecast Y.support Y.mass Y.bit k v)) := by
  unfold base
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  dsimp only
  have hcell (b : History k) := weighted_cell_eval X Y (n := n) ⟨k,a,b⟩
    (fun s => bitEntropy (xForecast X (n := n) ⟨k,a,b⟩*s))
  dsimp only at hcell
  simp_rw [hcell]
  let m := fiberMass X.support X.mass (trace X.bit k) a
  let x := fiberMass (X.support.filter (fun u => X.bit u k=true)) X.mass (trace X.bit k) a/m
  let H := fun v => Y.mass v*bitEntropy (x*fullForecast Y.support Y.mass Y.bit k v)
  change (∑ b : History k,m*(∑ v∈Y.support.filter (fun v => zipHistory k a (trace Y.bit k v)=b),H v)) =
    m*(∑ v∈Y.support,H v)
  rw [← mul_sum]
  congr 1
  exact Finset.sum_fiberwise_of_maps_to
    (show Y.support.toSet.MapsTo (fun v => zipHistory k a (trace Y.bit k v)) (univ : Finset (History k)) by intro _ _; simp) H

end
end FranklV10MaskedWorldTerms
#print axioms FranklV10MaskedWorldTerms.base_is_independent
