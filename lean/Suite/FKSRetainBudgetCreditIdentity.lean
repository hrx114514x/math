import Suite.FKSRetainBudgetGeometry

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C]
variable {ed : E → Finset V} {label : E → C}
attribute [local instance] Classical.propDecidable

/-- The rank-credit matrix, with the unique orientation used for the
pair budget, is exactly the sum over retained active leaves in any
actual second matching. Rank-two coverers contribute zero in both forms. -/
theorem RetainedCreditData.rankCredit_id (D : RetainedCreditData ed label) (t : Finset E)
    (y : E → ℝ) (cover : E → E) (ht : Matching ed t) (hmin : ∀ e, 2 ≤ (ed e).card)
    (hc : ∀ e, D.isLeaf e → D.active t (label e) → cover e ∈ t ∧ D.leaf e ∈ ed (cover e)) :
    (∑ e, ∑ f, creditRank ed y D.rankEvent t e f) =
      ∑ e, if D.isLeaf e ∧ D.active t (label e) then rankCredit (ed (cover e)).card*y e else 0 := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : D.isLeaf e ∧ D.active t (label e)
  · rw [if_pos he]
    obtain ⟨hin,hv⟩ := hc e he.1 he.2
    have hu (g : E) (hg : D.rankEvent t e g) : g = cover e := by
      by_contra hn
      obtain ⟨_,_,hgT,hgV,_⟩ := hg
      exact Finset.disjoint_left.mp (ht g hgT (cover e) hin hn) hgV hv
    rw [Finset.sum_eq_single (cover e)]
    · change (if D.rankEvent t e (cover e) ∧ cover e ∈ t then _ else 0) = _
      by_cases HH : 3 ≤ (ed (cover e)).card
      · rw [if_pos (show D.rankEvent t e (cover e) ∧ cover e ∈ t from
            ⟨⟨he.1,he.2,hin,hv,HH⟩,hin⟩)]
      · have H2 : (ed (cover e)).card = 2 := by have H := hmin (cover e); omega
        have HN : ¬ D.rankEvent t e (cover e) := fun HH' => HH HH'.2.2.2.2
        simp [HN,H2,rankCredit_values.1]
    · intro g _ hg
      have HN : ¬ D.rankEvent t e g := fun H => hg (hu g H)
      simp [creditRank,HN]
    · intro H
      exact False.elim (H (Finset.mem_univ _))
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro f _
    have hN : ¬ D.rankEvent t e f := fun H => he ⟨H.1,H.2.1⟩
    simp [creditRank,hN]

/-- Each avoiding edge is charged exactly once when the part has a
selected double cover. This rearranges the pair ledger into local 2w. -/
theorem RetainedCreditData.intersectionCredit_id
    (D : RetainedCreditData ed label) (t : Finset E) (y : E → ℝ) :
    (∑ e, ∑ f, creditIntersection y D.intersectionEvent t e f) =
      ∑ f, if D.avoids f ∧ D.active t (label f) ∧ (D.doubleCover t (label f)).isSome = true
        then 2*y f else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases H : D.avoids f ∧ D.active t (label f)
  · cases h : D.doubleCover t (label f) with
    | none =>
      simp [creditIntersection,RetainedCreditData.intersectionEvent,h]
    | some g =>
      have hg := (D.doubleCover_spec t (label f) g h).1
      rw [Finset.sum_eq_single g]
      · simp [creditIntersection,RetainedCreditData.intersectionEvent,H.1,H.2,h,hg]
      · intro e _ he
        have hn : ¬ D.intersectionEvent t e f := fun hp => he (Option.some.inj (hp.2.2.symm.trans h))
        simp [creditIntersection,hn]
      · intro hn
        exact False.elim (hn (Finset.mem_univ _))
  · have hN (e : E) : ¬ D.intersectionEvent t e f := fun hp => H ⟨hp.1,hp.2.1⟩
    simp only [creditIntersection,hN, false_and,if_false,Finset.sum_const_zero]
    split
    · next hp => exact False.elim (H ⟨hp.1,hp.2.1⟩)
    · rfl

#print axioms RetainedCreditData.rankCredit_id
#print axioms RetainedCreditData.intersectionCredit_id
end
end FKS
