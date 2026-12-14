import Suite.FranklV10FullGrid

namespace FranklV10LabeledGrid
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10FullGrid
open scoped Classical
noncomputable section
variable {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]

/-- A finite labeled list may repeat vector thresholds. Relabeling by the
threshold vector preserves the number of simultaneous response profiles. -/
theorem labeled_grid_harmonic (Q : Finset A) (v : A → (V → ℕ)) (m : V → ℕ)
    (hm : ∀ j,1≤m j) (hQ : ∀ a∈Q, admissible m (v a)) :
    harmonicScore (Q.image v) m ≤
      log ((grid m).image (fun x => Q.filter (fun a => x≤v a))).card := by
  have hC := FranklQueryRestriction.relabel_profiles Q (grid m) v
    (fun x a => x≤v a) (fun x e => x≤e) (by intros; rfl)
  rw [hC]
  exact full_grid_harmonic (Q.image v) m hm (by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact hQ _ ha)

end
end FranklV10LabeledGrid
#print axioms FranklV10LabeledGrid.labeled_grid_harmonic
