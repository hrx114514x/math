import Suite.FKSRetainBudgetAccounting

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [DecidableEq C] [Fintype C]

theorem orderedPartCost_singleton_exact (ed : E → Finset V) (x : E → ℝ) (label : E → C)
    (e : E) (c : C) (he : (ed e).Nonempty) (hsing : ∀ f, label f = c ↔ f = e) :
    orderedPartCost ed x label c = linearSurcharge ed e * edgeMass ed x e -
      ((ed e).card - 1 : ℝ)*(edgeMass ed x e)^2 := by
  classical
  have ov : overlap ed e e = (ed e).card := by simp [overlap]
  have ho : overlapTerm ed x e e = ((ed e).card : ℝ) * (edgeMass ed x e)^2 := by
    unfold overlapTerm edgeMass
    rw [ov]
    ring
  have hm : meetingTerm ed x e e = (edgeMass ed x e)^2 := by simp [meetingTerm,he,pow_two]
  have hpoint (f : E) :
      (∑ g, if f = e ∧ g = e then meetingTerm ed x f g - overlapTerm ed x f g else 0) =
        if f = e then meetingTerm ed x e e - overlapTerm ed x e e else 0 := by
    by_cases hh : f = e <;> simp [hh]
  unfold orderedPartCost
  simp_rw [hsing,hpoint]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,hm,ho]
  ring

/-- Unretained nonsingleton edges of positive mass make the simple
ordinary cost estimate strict, one labeled partition at a time. -/
theorem BlockerAssignment.unretained_singleton_strict
    {ed : E → Finset V} {h : E → ℝ} {s : Finset E}
    (a : BlockerAssignment ed h s) (c : E → Option V) (x : E → ℝ) (e : E)
    (hu : ¬ a.retained c e) (hr : 2 ≤ (ed e).card) (hx : 0 < x e) :
    orderedPartCost ed x (a.partLabel c) (Sum.inr e) <
      linearSurcharge ed e * edgeMass ed x e := by
  classical
  have Hsing (f : E) : a.partLabel c f = Sum.inr e ↔ f = e := by
    by_cases H : a.retained c f
    · simp [BlockerAssignment.partLabel,H]
      exact fun hf => hu (hf ▸ H)
    · simp [BlockerAssignment.partLabel,H]
  rw [orderedPartCost_singleton_exact ed x (a.partLabel c) e _ (Finset.card_pos.mp (by omega)) Hsing]
  have hR : (2:ℝ) ≤ (ed e).card := by exact_mod_cast hr
  have he : 0 < edgeMass ed x e :=
    mul_pos (div_pos one_pos (rankFactor_pos (by omega))) hx
  have Hpos : 0 < ((ed e).card - 1 : ℝ)*(edgeMass ed x e)^2 :=
    mul_pos (by linarith only [hR]) (pow_pos he _)
  linarith only [Hpos]

#print axioms orderedPartCost_singleton_exact
#print axioms BlockerAssignment.unretained_singleton_strict
end
end FKS
