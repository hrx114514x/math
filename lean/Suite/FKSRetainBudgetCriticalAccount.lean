import Suite.FKSRetainBudgetAllPay
import Suite.FKSRetainBudgetCatalogueApplication

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

theorem BlockerAssignment.catalogue_star_pivots
    (a : BlockerAssignment ed h s) (c : E → Option V) (x : E → ℝ) (v₀ : V)
    (hh : ∀ e, 0 < h e) (hs : MaximalWeight ed h s)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x)
    (hmin : ∀ e, 2 ≤ (ed e).card) (hinj : Function.Injective ed) :
    ∀ l ∈ (a.starCatalogue c x v₀ hh hs he hx hmin hinj).stars, ∃ f ∈ s, l = Sum.inl f := by
  intro l hl
  obtain ⟨f,hf,Heq⟩ := Finset.mem_image.mp hl
  exact ⟨f,(Finset.mem_filter.mp hf).1,Heq.symm⟩

theorem BlockerAssignment.sum_catalogue_deficits
    (a : BlockerAssignment ed h s) (c : E → Option V) (x : E → ℝ) (v₀ : V)
    (hh : ∀ e, 0 < h e) (hs : MaximalWeight ed h s)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x)
    (hmin : ∀ e, 2 ≤ (ed e).card) (hinj : Function.Injective ed) :
    let B := a.starCatalogue c x v₀ hh hs he hx hmin hinj
    (∑ f ∈ s, a.retainedDeficit c x f) ≤
      ∑ k : {k : E ⊕ E // k ∈ B.stars},
        (orderedPartCost ed x (a.partLabel c) k.1 -
          (1-cliqueMass (a.partLabel c) (edgeMass ed x) k.1)/3) := by
  classical
  dsimp only
  let label := a.partLabel c
  let B := a.starCatalogue c x v₀ hh hs he hx hmin hinj
  let G (k : E ⊕ E) := orderedPartCost ed x label k - (1-cliqueMass label (edgeMass ed x) k)/3
  change _ ≤ ∑ k : {k : E ⊕ E // k ∈ B.stars}, G k.1
  rw [← Finset.sum_subtype B.stars (fun _ => Iff.rfl) G]
  have H : (∑ k ∈ B.stars, G k) = ∑ f ∈ a.starLabels c x, (G (Sum.inl f)) := by
    change (∑ k ∈ (a.starLabels c x).image Sum.inl, G k) = _
    rw [Finset.sum_image]
    exact fun _ _ _ _ H => Sum.inl.inj H
  rw [H]
  exact a.drop_nonpositive_parts c x

/-- The actual one-sided cost account for every selected tie partition.
There are no assumed per-part or external-credit payments: they are
provided by the chosen catalogue, actual maximizing law, and the
verified residual construction. The remaining problem is bounding the
specific residual in graph-component expectation. -/
theorem BlockerAssignment.actual_partition_account
    (a : BlockerAssignment ed h s) (c : E → Option V) (x : E → ℝ) (v₀ : V)
    (p : Finset E → ℝ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ 1)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (hmin : ∀ e, 2 ≤ (ed e).card)
    (hinj : Function.Injective ed) (hp : ∀ t, 0 ≤ p t) (hpm : (∑ t, p t) = 1)
    (hz : ∀ e, marginal p e = α*edgeMass ed x e)
    (hm : ∀ t, 0 < p t → MaximalWeight ed h t)
    (cover : Finset E → E → E)
    (hc : ∀ t, 0 < p t → ∀ e,
      let B := a.starCatalogue c x v₀ hh hs he hx hmin hinj
      B.isLeaf e → B.creditData.active t (a.partLabel c e) →
        cover t e ∈ t ∧ B.leaf e ∈ ed (cover t e)) :
    let B := a.starCatalogue c x v₀ hh hs he hx hmin hinj
    let rank t e := (ed (cover t e)).card
    budgetSurplus ed x ≤ ((s.card : ℝ) - ∑ e, edgeMass ed x e)/3 +
      (∑ t, p t * (∑ e ∈ t, a.retainedOrdinary c e))/α +
      ∑ t, p t * B.totalResidual rank t := by
  classical
  dsimp only
  let B := a.starCatalogue c x v₀ hh hs he hx hmin hinj
  let rank (t : Finset E) (e : E) := (ed (cover t e)).card
  have hy (e : E) : 0 ≤ edgeMass ed x e :=
    mul_nonneg (div_nonneg zero_le_one (rankFactor_pos (by have H := hmin e; omega)).le) (hx.1 e)
  have hzm (e : E) : marginal p e ≤ edgeMass ed x e := by
    rw [hz e]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha' (hy e)
  have H := B.expected_all_pay x p cover hx (a.retained_partition c he hh hs)
    hmin hp hpm hzm (fun t ht => (hm t ht).1) hc
  have HF := a.sum_catalogue_deficits c x v₀ hh hs he hx hmin hinj
  exact a.one_partition_expected_account c x p α ha ha' he hx hh hs hp hz
    B.creditData (B.totalResidual rank) (HF.trans H)

#print axioms BlockerAssignment.catalogue_star_pivots
#print axioms BlockerAssignment.sum_catalogue_deficits
#print axioms BlockerAssignment.actual_partition_account
end
end FKS
