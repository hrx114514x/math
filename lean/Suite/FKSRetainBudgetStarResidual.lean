import Suite.FKSRetainBudgetClassification
import Suite.FKSRetainBudgetFour
import Suite.FKSRetainBudgetSmallSides

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V}

def clippedLeafResidual (m : ℕ) : ℝ :=
  (((max 4 m : ℕ) : ℝ)-4) / (3*(max 4 m:ℕ))

def ActualStarPartition.localResidual (S : ActualStarPartition ed)
    (rank : E → ℕ) (double : Bool) : ℝ :=
  if S.two.card = 4 then fourChoice S.two rank double else
    min (coverlistR S.two.card (S.two.filter (fun e => rank e = 2)).card)
      (clippedLeafResidual (S.two.filter fun e => rank e < 5).card)

theorem clippedLeafResidual_nonneg (m : ℕ) : 0 ≤ clippedLeafResidual m := by
  unfold clippedLeafResidual
  have h : (4:ℝ) ≤ (max 4 m:ℕ) := by exact_mod_cast (le_max_left 4 m)
  exact div_nonneg (sub_nonneg.mpr h) (by positivity)

theorem ActualStarPartition.localResidual_nonneg (S : ActualStarPartition ed)
    (rank : E → ℕ) (double : Bool) : 0 ≤ S.localResidual rank double := by
  unfold ActualStarPartition.localResidual
  split
  · exact fourChoice_nonneg _ _ _
  · exact le_min (le_max_left _ _) (clippedLeafResidual_nonneg _)

theorem ActualStarPartition.localResidual_pays (S : ActualStarPartition ed)
    (x : E → ℝ) (rank : E → ℕ) (double : Bool) (hx : Feasible ed x)
    (hcl : ∀ e f, (ed e ∩ ed f).Nonempty)
    (hrank : ∀ e ∈ S.two, 2 ≤ rank e) (hdouble : double = true → S.two.card = 4) :
    let y := edgeMass ed x
    let w := ∑ e ∈ S.avoid, y e
    let D := ∑ e ∈ S.two, rankCredit (rank e)*y e
    let DD := if double then 2*w else 0
    cliqueCost ed x-(1-(∑ e, y e))/3 ≤ (1/3-w)*(D+DD+S.localResidual rank double) := by
  dsimp only
  unfold ActualStarPartition.localResidual
  by_cases H : S.two.card = 4
  · rw [if_pos H]
    exact grouped_four_leaf_loss ed x S.center S.two S.large S.avoid S.leaf rank double hx hcl
      S.partition S.two_form S.high_center S.high_avoid S.leaf_inj H hrank
  · rw [if_neg H]
    have Hd : double = false := by cases double <;> simp_all
    simp only [Hd,Bool.false_eq_true,if_false,add_zero]
    have H5 : 5 ≤ S.two.card := by have K := S.large_enough; omega
    exact (grouped_large_leaf_loss ed x S.center S.two S.large S.avoid S.leaf rank hx hcl
      S.partition S.two_form S.high_center S.high_avoid S.leaf_inj H5 hrank).2

theorem clippedLeafResidual_zero (m : ℕ) (hm : m ≤ 4) : clippedLeafResidual m = 0 := by
  unfold clippedLeafResidual
  rw [max_eq_left hm]
  norm_num

theorem clippedLeafResidual_forest_rate (m : ℕ) (hm : 4 ≤ m) :
    clippedLeafResidual m ≤ ((m:ℝ)-1)/42 := by
  unfold clippedLeafResidual
  rw [max_eq_right hm]
  have hn : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  apply (div_le_iff₀ (mul_pos (by norm_num) hn)).mpr
  have H : 0 ≤ ((m:ℝ)-7)*((m:ℝ)-8) := by
    by_cases HH : m ≤ 7
    · have H7 : (m:ℝ) ≤ 7 := by exact_mod_cast HH
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [H7]) (by linarith only [H7])
    · have H8 : (8:ℝ) ≤ m := by exact_mod_cast (by omega : 8 ≤ m)
      exact mul_nonneg (by linarith only [H8]) (by linarith only [H8])
  nlinarith only [H]

/-- All positive residuals consume at least three integral units of the
actual low-rank forest budget, and at most 1/42 per unit. -/
theorem ActualStarPartition.localResidual_forest_rate (S : ActualStarPartition ed)
    (rank : E → ℕ) (double : Bool) (hp : 0 < S.localResidual rank double) :
    let m := (S.two.filter fun e => rank e < 5).card
    4 ≤ m ∧ S.localResidual rank double ≤ ((m:ℝ)-1)/42 := by
  dsimp only
  let m := (S.two.filter fun e => rank e < 5).card
  change 4 ≤ m ∧ S.localResidual rank double ≤ ((m:ℝ)-1)/42
  by_cases H : S.two.card = 4
  · have hnot : ¬ (double = true ∨ (∀ e ∈ S.two, 4 ≤ rank e) ∨ m ≤ 3) := by
      intro HH
      rw [ActualStarPartition.localResidual,if_pos H,fourChoice,if_pos HH] at hp
      exact (lt_irrefl _ hp)
    have hm : 4 ≤ m := by have H' := fun hh => hnot (Or.inr (Or.inr hh)); omega
    refine ⟨hm,?_⟩
    rw [ActualStarPartition.localResidual,if_pos H,fourChoice,if_neg hnot]
    have Hm : (4:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [Hm]
  · have hm : 4 ≤ m := by
      by_contra! h
      rw [ActualStarPartition.localResidual,if_neg H] at hp
      have Hz := clippedLeafResidual_zero m (by omega)
      have HP := (lt_min_iff.mp hp).2
      change 0 < clippedLeafResidual m at HP
      rw [Hz] at HP
      exact (lt_irrefl _ HP)
    constructor
    · exact hm
    · rw [ActualStarPartition.localResidual,if_neg H]
      exact (min_le_right _ _).trans (clippedLeafResidual_forest_rate m hm)

#print axioms ActualStarPartition.localResidual_pays
#print axioms clippedLeafResidual_forest_rate
#print axioms ActualStarPartition.localResidual_forest_rate
end
end FKS
