import Suite.FKSRetainBudgetLocalPay
import Suite.FKSRetainBudgetCatalogueSum

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C] [Fintype C]
variable {ed : E → Finset V} {label : E → C}

def RetainedStarCatalogue.totalResidual (B : RetainedStarCatalogue ed label)
    (rank : Finset E → E → ℕ) (t : Finset E) : ℝ := open Classical in
  ∑ c : {c : C // c ∈ B.stars}, if B.creditData.active t c.1 then
    (B.star c).localResidual (fun e => rank t e.1) (B.double t c.1).isSome else 0

theorem RetainedStarCatalogue.totalResidual_nonneg (B : RetainedStarCatalogue ed label)
    (rank : Finset E → E → ℕ) (t : Finset E) :
    0 ≤ B.totalResidual rank t := by
  classical
  unfold RetainedStarCatalogue.totalResidual
  apply Finset.sum_nonneg
  intro c _
  split
  · exact (B.star c).localResidual_nonneg _ _
  · exact le_rfl

theorem RetainedStarCatalogue.expected_all_pay
    (B : RetainedStarCatalogue ed label) (x : E → ℝ) (p : Finset E → ℝ)
    (cover : Finset E → E → E)
    (hx : Feasible ed x) (hcl : CliquePartition ed label)
    (hmin : ∀ e, 2 ≤ (ed e).card) (hp : ∀ t, 0 ≤ p t) (hpm : (∑ t, p t) = 1)
    (hz : ∀ e, marginal p e ≤ edgeMass ed x e)
    (hm : ∀ t, 0 < p t → Matching ed t)
    (hc : ∀ t, 0 < p t → ∀ e, B.isLeaf e → B.creditData.active t (label e) →
      cover t e ∈ t ∧ B.leaf e ∈ ed (cover t e)) :
    let rank t e := (ed (cover t e)).card
    let y := edgeMass ed x
    (∑ c : {c : C // c ∈ B.stars}, (orderedPartCost ed x label c.1 -
        (1-cliqueMass label y c.1)/3)) ≤
      ∑ t, p t * ((∑ e, ∑ f,
        (creditRank ed y B.creditData.rankEvent t e f +
          creditIntersection y B.creditData.intersectionEvent t e f)) + B.totalResidual rank t) := by
  classical
  dsimp only
  let rank (t : Finset E) (e : E) := (ed (cover t e)).card
  let y := edgeMass ed x
  let G (c : C) := orderedPartCost ed x label c - (1-cliqueMass label y c)/3
  let SC := {c : C // c ∈ B.stars}
  let pick (c : SC) (t : Finset E) :=
    if B.creditData.active t c.1 then B.unmaskedPayment c.1 c.2 x rank t else 0
  have budget (c : SC) : G c.1 ≤ ∑ t, p t*pick c t :=
    B.local_deficit_cleared c.1 c.2 x p rank hx hcl hmin (fun t e => hmin (cover t e)) hp hpm hz
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset SC)) (fun c _ => budget c)
  rw [Finset.sum_comm] at H
  simp only [← Finset.mul_sum] at H
  change _ ≤ _ at H
  apply H.trans_eq
  apply Finset.sum_congr rfl
  intro t _
  by_cases zero : p t = 0
  · simp [zero]
  have hpos : 0 < p t := lt_of_le_of_ne (hp t) (Ne.symm zero)
  apply congrArg (fun r : ℝ => p t*r)
  let active (c : C) := B.creditData.active t c
  let double (c : C) := (B.double t c).isSome = true
  let A (c : SC) := if active c.1 then
    ∑ e ∈ (B.star c).two, rankCredit (rank t e.1)*y e.1 else 0
  let D (c : SC) := if active c.1 ∧ double c.1 then
    ∑ e ∈ (B.star c).avoid, (2:ℝ)*y e.1 else 0
  let R (c : SC) := if active c.1 then
    (B.star c).localResidual (fun e => rank t e.1) (B.double t c.1).isSome else 0
  have hsplit (c : SC) : pick c t = A c + D c + R c := by
    rcases c with ⟨c,hc⟩
    by_cases HA : B.creditData.active t c <;>
      by_cases HD : (B.double t c).isSome = true <;>
      simp [pick,A,D,R,RetainedStarCatalogue.unmaskedPayment,active,double,
        HA,HD,Finset.mul_sum,y]
  have hie : (∑ c, D c) =
      ∑ f, ∑ e, creditIntersection y B.creditData.intersectionEvent t f e := by
    calc
      _ = ∑ c : SC, @ite ℝ (active c.1 ∧ double c.1)
          (Classical.propDecidable (active c.1 ∧ double c.1))
          (∑ e ∈ (B.star c).avoid, (2:ℝ)*y e.1) 0 := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases H : active c.1 ∧ double c.1 <;> simp [D,H]
      _ = ∑ e, if B.avoids e ∧ active (label e) ∧ double (label e) then 2*y e else 0 := by
        apply (B.all_avoids_flat (fun c => active c ∧ double c) (fun e => (2:ℝ)*y e)).trans
        apply Finset.sum_congr rfl
        intro e _
        by_cases H : B.avoids e ∧ active (label e) ∧ double (label e)
        · simp only [if_pos H]
        · simp only [if_neg H]
      _ = ∑ e, if B.creditData.avoids e ∧ B.creditData.active t (label e) ∧
          (B.creditData.doubleCover t (label e)).isSome = true then 2*y e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases H : B.avoids e ∧ active (label e) ∧ double (label e)
        · rw [if_pos H,if_pos (show B.creditData.avoids e ∧ B.creditData.active t (label e) ∧
            (B.creditData.doubleCover t (label e)).isSome = true from H)]
        · rw [if_neg H,if_neg (show ¬ (B.creditData.avoids e ∧ B.creditData.active t (label e) ∧
            (B.creditData.doubleCover t (label e)).isSome = true) from H)]
      _ = _ := (B.creditData.intersectionCredit_id t y).symm
  have hir : (∑ c, A c) = ∑ e, ∑ f, creditRank ed y B.creditData.rankEvent t e f := by
    exact (B.all_leaves_flat active (fun e => rankCredit (rank t e)*y e)).trans
      (B.creditData.rankCredit_id t y (cover t) (hm t hpos) hmin (hc t hpos)).symm
  simp_rw [hsplit,Finset.sum_add_distrib]
  rw [hir,hie]
  rfl

#print axioms RetainedStarCatalogue.totalResidual_nonneg
#print axioms RetainedStarCatalogue.expected_all_pay
end
end FKS
