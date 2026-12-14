import Suite.FKSGroupGainCleanLeafCover
import Suite.FKSGroupGainHighProjection

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]

/-- Original low-label insertion test gives the literal cover on the
projected high matching and high-labelled catalogue. -/
theorem gain_projected_clean_leaf_cover
    (ed : E→Finset V) (h : E→ℝ) (H t : Finset E) (δ : ℝ)
    (label : {e : E // e∈H}→C)
    (B : RetainedStarCatalogue (fun e : {e : E // e∈H} => ed e.1) label)
    (e : {e : E // e∈H}) (he : B.isLeaf e)
    (hAct : B.creditData.active (gainHighProject H t) (label e))
    (hClean : gainLowCost ed h H t e.1≤δ) (hPrice : δ+δ<h e.1)
    (hne : ∀ f,(ed f).Nonempty) (hM : Matching ed t)
    (hNear : GainLocalInsertBound ed h H t δ) :
    ∃! f : {f : E // f∈H},f∈gainHighProject H t ∧ B.leaf e∈ed f.1 := by
  classical
  have HB := gainNear_single_insert_local ed h H t δ e.1 e.2 hne hM hNear
  let Q := blockers ed (t∩H) e.1
  have HQ : Q.Nonempty := by
    by_contra HN
    have H0 : Q=∅ := Finset.not_nonempty_iff_eq_empty.mp HN
    change h e.1≤capacityPrice h Q+gainLowCost ed h H t e.1+δ at HB
    simp only [H0,capacityPrice,Finset.sum_empty,zero_add] at HB
    linarith only [HB,hPrice,hClean]
  obtain ⟨f,hf⟩ := HQ
  obtain ⟨hfT,hfhit⟩ := Finset.mem_filter.mp hf
  obtain ⟨hf₁,hf₂⟩ := Finset.mem_inter.mp hfT
  let f' : {f : E // f∈H} := ⟨f,hf₂⟩
  have HF : f'∈gainHighProject H t := (gainHighProject_mem H t f').mpr hf₁
  obtain ⟨v,hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hfhit
  obtain ⟨hve,hvf⟩ := Finset.mem_inter.mp hv
  rw [← (B.leaf_form e he).2] at hve
  have HL : B.leaf e∈ed f'.1 := by
    rcases (by simpa using hve : v=B.center (label e) ∨ v=B.leaf e) with rfl | rfl
    · exact False.elim ((hAct f' HF).2 hvf)
    · exact hvf
  refine ⟨f',⟨HF,HL⟩,?_⟩
  intro g hg
  by_contra Hne
  exact Finset.disjoint_left.mp
    (hM g.1 ((gainHighProject_mem H t g).mp hg.1) f hf₁ (fun h => Hne (Subtype.ext h))) hg.2 HL

#print axioms gain_projected_clean_leaf_cover
end
end FKS
