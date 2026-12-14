import Suite.FKSGroupGainLocalAdaptive
import Suite.FKSGroupGainReserveSubtype

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- A clique retaining the full stated static reserve still obeys the
deterministic 2u/3 ceiling needed for activation elasticity. -/
theorem gain_reserved_excess_le_two_mass
    (ed : E→Finset V) (x : E→ℝ) (hx : Feasible ed x) (hr : ∀ e,2≤(ed e).card)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) :
    gainReservedExcess ed x≤(2/3)*(∑ e∈Finset.univ.filter (fun e=>(ed e).card=2),edgeMass ed x e) := by
  classical
  let drop := Finset.univ.filter (fun e => (ed e).card=2)
  let x' (e : E) := if e∈drop then 0 else x e
  let label (e : E) := decide (e∉drop)
  let k := true
  have H := gain_reserved_clique_two_deletion_excess ed x drop hx
    (fun e he => (Finset.mem_filter.mp he).2) hcl
  change gainReservedExcess ed x≤gainReservedExcess ed x'+_ at H
  have HS (e : {e : E // label e=k}) : 3≤(ed e.1).card := by
    have HH : e.1∉drop := by simpa [label,k] using e.2
    have hr' := hr e.1
    by_contra! he
    exact HH (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  have Hpos := gain_high_reserved_clique_cost (fun e : {e : E // label e=k} => ed e.1)
    (fun e => x e.1) (feasible_label_subtype ed x label k hx) HS (fun e f => hcl e.1 f.1)
  rw [gain_reserved_cost_label_subtype,clique_mass_label_subtype] at Hpos
  have HC : orderedPartCost ed x label k=cliqueCost ed x' := by
    unfold orderedPartCost linearSurcharge cliqueCost internalCost
    simp only [if_true]
    congr 1
    · apply Finset.sum_congr rfl
      intro e _
      by_cases HE : e∈drop <;> simp [label,k,x',edgeMass,HE]
    · apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      by_cases HE : e∈drop <;> by_cases HF : f∈drop <;>
        simp [label,k,x',edgeMass,meetingTerm,overlapTerm,HE,HF,hcl]
  have HM : cliqueMass label (edgeMass ed x) k=∑ e,edgeMass ed x' e := by
    unfold cliqueMass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases HE : e∈drop <;> simp [label,k,x',edgeMass,HE]
  have HR : gainOrderedPartReserve ed label (edgeMass ed x) k=gainInternalReserve ed x' := by
    unfold gainOrderedPartReserve gainInternalReserve
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    by_cases HE : e∈drop <;> by_cases HF : f∈drop
    all_goals simp [label,k,x',edgeMass,gainStaticPairTerm,HE,HF] <;> ring
  rw [HC,HM,HR] at Hpos
  have Hnon : gainReservedExcess ed x' ≤ 0 := by
    unfold gainReservedExcess gainReservedCliqueCost
    linarith only [Hpos]
  linarith only [H,Hnon]

#print axioms gain_reserved_excess_le_two_mass
end
end FKS
