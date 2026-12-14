import Suite.FKSEqualityBasicLaw

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem feasible_subtype (ed : E → Finset V) (x : E → ℝ) (hx : Feasible ed x)
    (P : E → Prop) [DecidablePred P] :
    Feasible (fun e : {e // P e} => ed e.val) (fun e => x e.val) := by
  classical
  refine ⟨fun e => hx.1 e.val,fun v => ?_⟩
  change (∑ e ∈ Finset.univ.filter (fun e : {e // P e} => v∈ed e.val), x e.val) ≤ 1
  rw [Finset.sum_filter,← Finset.subtype_univ P,Finset.sum_subtype_eq_sum_filter (fun e =>
    if v∈ed e then x e else 0),Finset.sum_filter]
  have hRow := hx.2 v
  rw [Finset.sum_filter] at hRow
  -- Pointwise nonnegative restriction.
  have H (e : E) : (if P e then if v∈ed e then x e else 0 else 0) ≤
      (if v∈ed e then x e else 0) := by
    by_cases HP : P e <;> by_cases Hv : v∈ed e <;> simp [HP,Hv,hx.1 e]
  exact (Finset.sum_le_sum (s:=(Finset.univ : Finset E)) (fun e _ => H e)).trans hRow

theorem matching_disjoint_union (ed : E → Finset V) (a b : Finset E)
    (ha : Matching ed a) (hb : Matching ed b)
    (h : ∀ e∈a, ∀ f∈b, Disjoint (ed e) (ed f)) :
    Matching ed (a∪b) := by
  intro e he f hf hne
  rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hf with hf|hf
  · exact ha e he f hf hne
  · exact h e he f hf
  · exact (h f hf e he).symm
  · exact hb e he f hf hne

theorem matchingScore_has_max (ed : E → Finset V) (w : E → ℝ) :
    ∃ s, MaximalWeight ed w s := by
  classical
  let F := (Finset.univ : Finset (Finset E)).filter (Matching ed)
  obtain ⟨s,hs,hMax⟩ := Finset.exists_max_image F (matchingScore w)
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Matching]⟩⟩
  exact ⟨s,(Finset.mem_filter.mp hs).2,fun t ht =>
    hMax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)⟩

theorem adjustedPrice_split_subtype (ed : E → Finset V) (w x : E → ℝ)
    (P : E → Prop) [DecidablePred P] :
    adjustedPrice (fun e : {e // P e} => ed e.val) (fun e => w e.val) (fun e => x e.val) +
      adjustedPrice (fun e : {e // ¬P e} => ed e.val) (fun e => w e.val) (fun e => x e.val) =
      adjustedPrice ed w x := by
  simp only [adjustedPrice_eval,objective,edgeMass]
  let f (e : E) := w e * (discount (ed e).card*x e)
  change (∑ e : {e // P e}, f e.val) + (∑ e : {e // ¬P e}, f e.val) = ∑ e,f e
  rw [← Finset.subtype_univ P,Finset.sum_subtype_eq_sum_filter f,
    ← Finset.subtype_univ (fun e => ¬P e),Finset.sum_subtype_eq_sum_filter f]
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : P e <;> simp [h]

/-- The original supporting equality restricts to either physically
    disjoint group. The two maxima are real maxima over their finite
    matching sets, not supplied as an extra premise. -/
theorem optimalFracFace_restrict_disjoint (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (he : ∀ e, (ed e).Nonempty) (ht : ∀ s, Matching ed s → matchingScore w s ≤ M)
    (x : E → ℝ) (hx : x ∈ optimalFracFace ed w M)
    (P : E → Prop) [DecidablePred P]
    (hD : ∀ e f, P e → ¬P f → Disjoint (ed e) (ed f)) :
    let eP (e : {e : E // P e}) := ed e.val
    let xP (e : {e : E // P e}) := x e.val
    let wP (e : {e : E // P e}) := w e.val
    ∃ B, xP ∈ optimalFracFace eP wP B ∧
      ∀ s, Matching eP s → matchingScore wP s ≤ B := by
  classical
  let E₁ := {e : E // P e}
  let E₂ := {e : E // ¬P e}
  let e₁ (e : E₁) := ed e.val
  let e₂ (e : E₂) := ed e.val
  let w₁ (e : E₁) := w e.val
  let w₂ (e : E₂) := w e.val
  let x₁ (e : E₁) := x e.val
  let x₂ (e : E₂) := x e.val
  let ι₁ : E₁ ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let ι₂ : E₂ ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨a,ha⟩ := matchingScore_has_max e₁ w₁
  obtain ⟨b,hb⟩ := matchingScore_has_max e₂ w₂
  let B₁ := matchingScore w₁ a
  let B₂ := matchingScore w₂ b
  have hB₁ (s : Finset E₁) (hs : Matching e₁ s) : matchingScore w₁ s ≤ B₁ := ha.2 s hs
  have hB₂ (s : Finset E₂) (hs : Matching e₂ s) : matchingScore w₂ s ≤ B₂ := hb.2 s hs
  have hX₁ : Feasible e₁ x₁ := feasible_subtype ed x hx.1 P
  have hX₂ : Feasible e₂ x₂ := feasible_subtype ed x hx.1 (fun e => ¬P e)
  have hU₁ := adjustedPrice_upper_bound e₁ w₁ B₁ (fun e => he e.val) hB₁ x₁ hX₁
  have hU₂ := adjustedPrice_upper_bound e₂ w₂ B₂ (fun e => he e.val) hB₂ x₂ hX₂
  have hMatch := matching_disjoint_union ed (a.map ι₁) (b.map ι₂)
    (matching_map_subtype ed a ha.1) (matching_map_subtype ed b hb.1)
    (by
      intro e he f hf
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hf
      exact hD i.val j.val i.property j.property)
  have hd : Disjoint (a.map ι₁) (b.map ι₂) := Finset.disjoint_left.mpr (by
    intro u hu hv
    have hi : P u := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
      exact i.property
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    exact (j.property hi).elim)
  have hUB : B₁+B₂≤M := by
    have H := ht _ hMatch
    rw [matchingScore,Finset.sum_union hd] at H
    change matchingScore w (a.map ι₁)+matchingScore w (b.map ι₂) ≤ M at H
    rwa [score_map_subtype,score_map_subtype] at H
  have HS := adjustedPrice_split_subtype ed w x P
  change adjustedPrice e₁ w₁ x₁+adjustedPrice e₂ w₂ x₂=adjustedPrice ed w x at HS
  have hxM : adjustedPrice ed w x=M := hx.2
  rw [hxM] at HS
  refine ⟨B₁,⟨hX₁,?_⟩,hB₁⟩
  change adjustedPrice e₁ w₁ x₁=B₁
  linarith only [hU₁,hU₂,hUB,HS]

#print axioms feasible_subtype
#print axioms optimalFracFace_restrict_disjoint
end
end FKS
