import Suite.FKSGroupGainLocalOmissionPoint
import Suite.FKSRetainBudgetCatalogueProbability

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E→Finset V} {label : E→C}

/-- Every surviving clean two-edge has a unique HIGH leaf cover in
the actual original second sample; no fictitious assignment is used. -/
theorem RetainedStarCatalogue.gain_actual_clean_leaf_cover
    (B : RetainedStarCatalogue ed label) (h : E→ℝ) (H t : Finset E)
    (δ : ℝ) (e : E) (he : B.isLeaf e) (heH : e∈H)
    (hAct : B.creditData.active (t∩H) (label e))
    (hClean : gainLowCost ed h H t e≤δ) (hPrice : δ+δ<h e)
    (hne : ∀ e,(ed e).Nonempty) (hM : Matching ed t) (hNear : GainLocalInsertBound ed h H t δ) :
    ∃! f, f∈t∩H ∧ B.leaf e∈ed f := by
  classical
  have HB := gainNear_single_insert_local ed h H t δ e heH hne hM hNear
  let Q := blockers ed (t∩H) e
  have HQ : Q.Nonempty := by
    by_contra HN
    have H0 : Q=∅ := Finset.not_nonempty_iff_eq_empty.mp HN
    change h e ≤ capacityPrice h Q+gainLowCost ed h H t e+δ at HB
    simp only [H0,capacityPrice,Finset.sum_empty,zero_add] at HB
    linarith only [HB,hPrice,hClean]
  obtain ⟨f,hf⟩ := HQ
  obtain ⟨hfT,hfhit⟩ := Finset.mem_filter.mp hf
  obtain ⟨v,hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hfhit
  obtain ⟨hve,hvf⟩ := Finset.mem_inter.mp hv
  rw [← (B.leaf_form e he).2] at hve
  have HL : B.leaf e∈ed f := by
    rcases (by simpa using hve : v=B.center (label e) ∨ v=B.leaf e) with rfl | rfl
    · exact False.elim ((hAct f hfT).2 hvf)
    · exact hvf
  refine ⟨f,⟨hfT,HL⟩,?_⟩
  intro g hg
  by_contra Hne
  exact Finset.disjoint_left.mp
    (hM g (Finset.mem_inter.mp hg.1).1 f (Finset.mem_inter.mp hfT).1 Hne) hg.2 HL

#print axioms RetainedStarCatalogue.gain_actual_clean_leaf_cover
end
end FKS
