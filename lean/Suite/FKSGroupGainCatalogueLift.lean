import Suite.FKSGroupGainCatalogueAllPay
import Suite.FKSGroupGainReservedClassify

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- The full positive-excess clipped catalogue for an actual robust
partition. There is no assumed star record: the labelled mass and
reserve are pulled back to the real part subtype and classified. -/
def gainReservedCatalogue (ed : E→Finset V) (label : E→E⊕E)
    (x : E→ℝ) (s : Finset E) (v₀ : V)
    (hx : Feasible ed x) (hcl : CliquePartition ed label)
    (hmin : ∀ e,2≤(ed e).card) (hi : Function.Injective ed) :
    RetainedStarCatalogue ed label := by
  let G (c : E⊕E) := orderedPartCost ed x label c+
    gainOrderedPartReserve ed label (edgeMass ed x) c-(1-cliqueMass label (edgeMass ed x) c)/3
  let A : Finset (E⊕E) := (s.filter (fun f => 0<G (Sum.inl f))).image Sum.inl
  refine ⟨A,v₀,?_⟩
  intro c
  have HG : 0<G c.1 := by
    obtain ⟨f,hf,Hf⟩ := Finset.mem_image.mp c.2
    rw [← Hf]
    exact (Finset.mem_filter.mp hf).2
  let ed' (e : {e : E // label e=c.1}) := ed e.1
  let x' (e : {e : E // label e=c.1}) := x e.1
  have H := gain_actual_reserved_clique_baseline_or_star ed' x'
    (feasible_label_subtype ed x label c.1 hx) (fun e f => hcl e.1 f.1 (e.2.trans f.2.symm))
    (fun e => hmin e.1) (fun _ _ hh => Subtype.ext (hi hh))
  refine Classical.choice (H.resolve_left ?_)
  dsimp only [ed',x']
  rw [gain_reserved_cost_label_subtype,clique_mass_label_subtype]
  intro K
  unfold G at HG
  linarith only [K,HG]

theorem gain_reservedCatalogue_pays_all_parts (ed : E→Finset V) (label : E→E⊕E)
    (x : E→ℝ) (s : Finset E) (v₀ : V)
    (hx : Feasible ed x) (hcl : CliquePartition ed label)
    (hmin : ∀ e,2≤(ed e).card) (hi : Function.Injective ed) :
    let B := gainReservedCatalogue ed label x s v₀ hx hcl hmin hi
    (∑ f∈s,B.gainReservedDeficit x (Sum.inl f))≤
      ∑ c : {c // c∈B.stars},B.gainReservedDeficit x c.1 := by
  classical
  dsimp only
  let B := gainReservedCatalogue ed label x s v₀ hx hcl hmin hi
  let G := B.gainReservedDeficit x
  rw [← Finset.sum_subtype B.stars (fun _ => Iff.rfl) G]
  change (∑ f∈s,G (Sum.inl f))≤∑ c∈(s.filter (fun f => 0<G (Sum.inl f))).image Sum.inl,G c
  rw [Finset.sum_image (fun _ _ _ _ H => Sum.inl.inj H)]
  rw [Finset.sum_filter]
  exact Finset.sum_le_sum (fun f _ => by
    by_cases H : 0<G (Sum.inl f)
    · simp [H]
    · simpa [H] using le_of_not_gt H)

#print axioms gain_reservedCatalogue_pays_all_parts
end
end FKS
