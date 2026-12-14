import Suite.FKSEqualityRestriction

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem matching_subtype_restrict (ed : E → Finset V) (s : Finset E) (hs : Matching ed s)
    (R : E → Prop) [DecidablePred R] :
    Matching (fun e : {e // R e} => ed e.val) (s.subtype R) := by
  intro a ha b hb hne
  exact hs a.val (Finset.mem_subtype.mp ha) b.val (Finset.mem_subtype.mp hb)
    (fun H => hne (Subtype.ext H))

theorem score_subtype_nonzero (w : E → ℝ) (s : Finset E)
    (R : E → Prop) [DecidablePred R] (h0 : ∀ e, ¬R e → w e=0) :
    matchingScore (fun e : {e // R e} => w e.val) (s.subtype R)=matchingScore w s := by
  classical
  let I : {e // R e} ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  rw [← score_map_subtype w (s.subtype R)]
  change matchingScore w ((s.subtype R).map I)=_
  have HE : (s.subtype R).map I=s.filter R := Finset.subtype_map R
  rw [HE]
  simp only [matchingScore,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : R e <;> simp [h,h0]

theorem adjustedPrice_subtype_nonzero (ed : E → Finset V) (w x : E → ℝ)
    (R : E → Prop) [DecidablePred R] (h0 : ∀ e, ¬R e → w e=0) :
    adjustedPrice (fun e : {e // R e} => ed e.val) (fun e => w e.val) (fun e => x e.val) =
      adjustedPrice ed w x := by
  have H := adjustedPrice_split_subtype ed w x R
  have H0 : adjustedPrice (fun e : {e // ¬R e} => ed e.val) (fun e => w e.val) (fun e => x e.val) = 0 := by
    simp only [adjustedPrice_eval,objective]
    exact Finset.sum_eq_zero (fun e _ => by simp [h0 e.val e.property])
  simpa only [H0,add_zero] using H

/-- Deleted zero-price labels need not be disjoint. This operation
    preserves the same numerical exposed value on the original feasible
    weights and every surviving matching's price bound. -/
theorem optimalFracFace_restrict_zero_price (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (ht : ∀ s, Matching ed s → matchingScore w s ≤ M)
    (x : E → ℝ) (hx : x ∈ optimalFracFace ed w M)
    (R : E → Prop) [DecidablePred R] (h0 : ∀ e, ¬R e → w e=0) :
    let edR (e : {e : E // R e}) := ed e.val
    let xR (e : {e : E // R e}) := x e.val
    let wR (e : {e : E // R e}) := w e.val
    xR ∈ optimalFracFace edR wR M ∧ ∀ s, Matching edR s → matchingScore wR s ≤ M := by
  refine ⟨⟨feasible_subtype ed x hx.1 R,?_⟩,fun s hs => ?_⟩
  · change adjustedPrice _ _ _ = M
    rw [adjustedPrice_subtype_nonzero ed w x R h0]
    exact hx.2
  · rw [← score_map_subtype w s]
    exact ht _ (matching_map_subtype ed s hs)

#print axioms optimalFracFace_restrict_zero_price
end
end FKS
