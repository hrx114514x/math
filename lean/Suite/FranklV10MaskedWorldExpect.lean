import Suite.FranklV10MaskedWorldTerms

namespace FranklV10MaskedWorldExpect
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedCoarsen
open FranklV10MaskedTraceProduct FranklV10MaskedWorld FranklV10MaskedSiteTower FranklV10MaskedCoarsenTower
open FranklV10MaskedWorldTerms
noncomputable section
variable {U V : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

theorem expectation_weighted_forecast (X : Words U) (Y : Words V) (n : ℕ)
    (f : Fin n → ℝ→ℝ) :
    (∑ j : Cell n,outer X Y j*xForecast X j*
      (∑ v∈atomCell Y j,w Y j v*f j.1 (yForecast Y j v))) =
    ∑ k : Fin n,
      (∑ u∈X.support.filter (fun u => X.bit u k=true),X.mass u) *
      (∑ v∈Y.support,Y.mass v*f k (fullForecast Y.support Y.mass Y.bit k v)) := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  let M := fun (a : History k) => fiberMass X.support X.mass (trace X.bit k) a
  let Q := fun (a : History k) => fiberMass (X.support.filter (fun u => X.bit u k=true)) X.mass (trace X.bit k) a
  let H := fun v => Y.mass v*f k (fullForecast Y.support Y.mass Y.bit k v)
  have hcell (a b : History k) :
      outer X Y (n := n) ⟨k,a,b⟩ * xForecast X ⟨k,a,b⟩ *
        (∑ v∈atomCell Y ⟨k,a,b⟩,w Y ⟨k,a,b⟩ v*f k (yForecast Y ⟨k,a,b⟩ v)) =
      Q a*(∑ v∈Y.support.filter (fun v => zipHistory k a (trace Y.bit k v)=b),H v) := by
    rw [mul_comm (outer X Y _) (xForecast X _),mul_assoc,weighted_cell_eval X Y ⟨k,a,b⟩ (f k)]
    change (Q a/M a)*(M a*(∑ v∈Y.support.filter (fun v => zipHistory k a (trace Y.bit k v)=b),H v))=_
    by_cases hM : M a=0
    · have hn : 0≤Q a := mass_nonneg _ _ _ _ (fun u hu => X.nn u (mem_filter.mp hu).1)
      have hq : Q a≤M a := mass_mono _ _ _ _ _ X.nn (filter_subset _ _)
      have hQ : Q a=0 := le_antisymm (hq.trans (le_of_eq hM)) hn
      simp [hM,hQ]
    · field_simp <;> ring
  have hsum :
      (∑ a : History k,∑ b : History k, outer X Y (n := n) ⟨k,a,b⟩*xForecast X ⟨k,a,b⟩*
        (∑ v∈atomCell Y ⟨k,a,b⟩,w Y ⟨k,a,b⟩ v*f k (yForecast Y ⟨k,a,b⟩ v))) =
      ∑ a : History k,Q a*(∑ v∈Y.support,H v) := by
    apply sum_congr rfl
    intro a _
    simp_rw [hcell,← mul_sum]
    congr 1
    exact Finset.sum_fiberwise_of_maps_to
      (show Y.support.toSet.MapsTo (fun v => zipHistory k a (trace Y.bit k v)) (univ : Finset (History k)) by intro _ _; simp) H
  dsimp only
  rw [hsum,← sum_mul]
  change (∑ a : History k,Q a)*(∑ v∈Y.support,H v)=_
  congr 1
  exact Finset.sum_fiberwise_of_maps_to
    (show (X.support.filter (fun u => X.bit u k=true)).toSet.MapsTo (trace X.bit k)
      (univ : Finset (History k)) by intro _ _; simp) X.mass

/-- B is exactly the paper's product of the first marginal frequency
and the second full-forecast marginal tail expectation. -/
theorem tail_is_marginal (X : Words U) (Y : Words V) (n : ℕ) (b : ℝ) :
    tail X Y n b =
      ∑ k : Fin n,
        (∑ u∈X.support.filter (fun u => X.bit u k=true),X.mass u) *
        (∑ v∈Y.support,Y.mass v*tailKL b (fullForecast Y.support Y.mass Y.bit k v)) :=
  expectation_weighted_forecast X Y n (fun _ => tailKL b)

end
end FranklV10MaskedWorldExpect
#print axioms FranklV10MaskedWorldExpect.expectation_weighted_forecast
#print axioms FranklV10MaskedWorldExpect.tail_is_marginal
