import Suite.MatroidV22TransversalObstructionOriginal

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The same literal rank-two counterexample excludes weighted copies
whose distinct-label matchings are required to project independently.
The masses here aggregate all copies sharing a label/representative pair. -/
theorem original_transversal_rank_two_copy_obstruction
    (m : ℕ) (hm : 2≤m)
    (V : Type) [Fintype V] [DecidableEq V]
    (w : (Fin 3×Fin m)→V→ℝ) (hw : ∀ e v,0≤w e v)
    (hRow : ∀ e,(∑ v : V,w e v)=2/(3*(m:ℝ)))
    (hCap : ∀ v,(∑ e,w e v)≤1)
    (hSafe : ∀ S : Finset (Fin 3×Fin m),∀ f : (Fin 3×Fin m)→V,
      Set.InjOn f (↑S : Set (Fin 3×Fin m)) →
      (∀ e∈S,0<w e (f e)) → min 2 (S.image Prod.fst).card=S.card) : False := by
  classical
  obtain ⟨_,_,_,hNo⟩ := original_transversal_rank_two_obstruction m hm
  apply hNo V (fun e v => 0<w e v) _ hSafe
  intro S
  let N := (Finset.univ : Finset V).filter (fun v => ∃ e∈S,0<w e v)
  change rankLoad (fun _ => 2/(3*(m:ℝ))) S ≤ (N.card:ℝ)
  calc
    _ = ∑ e∈S,∑ v : V,w e v := Finset.sum_congr rfl (fun e _ => (hRow e).symm)
    _ = ∑ v : V,∑ e∈S,w e v := Finset.sum_comm
    _ = ∑ v∈N,∑ e∈S,w e v := (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv =>
      Finset.sum_eq_zero (fun e he => le_antisymm (le_of_not_gt (fun hp =>
        hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,he,hp⟩))) (hw e v)))).symm
    _ ≤ ∑ _∈N,(1:ℝ) := Finset.sum_le_sum (fun v _ =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hw e v)).trans (hCap v))
    _ = _ := by simp

#print axioms original_transversal_rank_two_copy_obstruction
end
end MatroidBounds
