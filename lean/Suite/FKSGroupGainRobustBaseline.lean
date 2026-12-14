import Suite.FKSRetainBudgetAccounting

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C] [Fintype C]

/-- Baseline for any actual before-sample partition. No optimization
or positivity assumption is placed on the first draw's prices. -/
theorem gain_robust_partition_baseline (ed : E→Finset V)
    (label : E→E⊕E) (x : E→ℝ) (s : Finset E) (R : E→Prop)
    [DecidablePred R] (he : ∀ e,(ed e).Nonempty)
    (hleft : ∀ e,R e→∃ f∈s,label e=Sum.inl f)
    (hright : ∀ e,¬R e→label e=Sum.inr e) :
    let y := edgeMass ed x
    let fee (e : E) : ℝ := if R e then 0 else 1/3+linearSurcharge ed e
    let deficit (f : E) := orderedPartCost ed x label (Sum.inl f) -
        (1-cliqueMass label y (Sum.inl f))/3
    internalCost label ed x≤((s.card:ℝ)-(∑ e,y e))/3+
      (∑ e,y e*fee e)+∑ f∈s,deficit f := by
  classical
  dsimp only
  let y := edgeMass ed x
  let L (e : E) := linearSurcharge ed e
  let F (f : E) : ℝ := cliqueMass label y (Sum.inl f)
  let A := orderedPartCost ed x label
  let B (f : E) := A (Sum.inl f) - (1 - F f)/3
  have hL (f : E) (hf : f∉s) : A (Sum.inl f)=0 := by
    apply orderedPartCost_empty
    intro e H
    by_cases Hr : R e
    · obtain ⟨g,hg,hgE⟩ := hleft e Hr
      exact hf ((Sum.inl.inj (hgE.symm.trans H)) ▸ hg)
    · rw [hright e Hr] at H
      cases H
  have hR (f : E) : A (Sum.inr f)≤ if R f then 0 else L f*y f := by
    by_cases H : R f
    · rw [if_pos H,show A (Sum.inr f)=0 from by
        apply orderedPartCost_empty
        intro e heq
        by_cases K : R e
        · obtain ⟨g,_,Hg⟩ := hleft e K
          rw [Hg] at heq
          cases heq
        · rw [hright e K] at heq
          exact K ((Sum.inr.inj heq).symm ▸ H)]
    · rw [if_neg H]
      apply singleton_ordered_cost_le ed x label he
      intro e
      constructor
      · intro Hq
        by_cases K : R e
        · obtain ⟨g,_,Hg⟩ := hleft e K
          rw [Hg] at Hq
          cases Hq
        · rw [hright e K] at Hq
          exact Sum.inr.inj Hq
      · rintro rfl
        exact hright e H
  have hm : (∑ f∈s,F f) = ∑ e,if R e then y e else 0 := by
    unfold F cliqueMass
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : R e
    · obtain ⟨g,hg,Hg⟩ := hleft e H
      simp [H,Hg,Finset.sum_ite_eq,hg]
    · simp [H,hright e H]
  have hsum : internalCost label ed x = (∑ f ∈ s, A (Sum.inl f)) + ∑ f, A (Sum.inr f) := by
    rw [← sum_ordered_parts ed x label,Fintype.sum_sum_type]
    change (∑ f, A (Sum.inl f)) + _ = _
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ s) (fun f _ hf => hL f hf)).symm
  have hb : (∑ f ∈ s, A (Sum.inl f)) =
      ∑ f ∈ s, B f + (((s.card:ℝ) - ∑ f ∈ s, F f)/3) := by
    dsimp only [B]
    simp only [← Finset.sum_div, Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
    ring
  have hr := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun f _ => hR f)
  have hc :
      (∑ e, y e * (if R e then 0 else 1/3 + L e)) =
      (∑ e, if R e then 0 else L e * y e) +
        ((∑ e, y e) - ∑ e, if R e then y e else 0)/3 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : R e <;> simp [H] <;> ring
  change internalCost label ed x ≤ ((s.card:ℝ) - ∑ e, y e)/3 +
        (∑ e, y e * (if R e then 0 else 1/3 + L e)) + ∑ f ∈ s, B f
  rw [hsum,hb,hm,hc]
  linarith only [hr]

#print axioms gain_robust_partition_baseline
end
end FKS
