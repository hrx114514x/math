import Suite.FKSRetainBudgetCatalogueProbability
import Suite.FKSRetainBudgetStarResidual

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C] [Fintype C]
variable {ed : E → Finset V} {label : E → C}

def RetainedStarCatalogue.unmaskedPayment (B : RetainedStarCatalogue ed label)
    (c : C) (hc : c ∈ B.stars) (x : E → ℝ)
    (rank : Finset E → E → ℕ) (t : Finset E) : ℝ :=
  let U := B.star ⟨c,hc⟩
  let y := edgeMass ed x
  let D := ∑ e ∈ U.two, rankCredit (rank t e.1) * y e.1
  let w := ∑ e ∈ U.avoid, y e.1
  let b := (B.double t c).isSome
  D + (if b then 2*w else 0) + U.localResidual (fun e => rank t e.1) b

/-- A single actual retained part is paid in expectation. The only
input about a covering-rank selector here is rank≥2; matching geometry
and the separate credit identity give the source's actual selector. -/
theorem RetainedStarCatalogue.local_deficit_cleared
    (B : RetainedStarCatalogue ed label) (c : C) (hc : c ∈ B.stars)
    (x : E → ℝ) (p : Finset E → ℝ) (rank : Finset E → E → ℕ)
    (hx : Feasible ed x) (hcl : CliquePartition ed label)
    (hmin : ∀ e, 2 ≤ (ed e).card) (hrank : ∀ t e, 2 ≤ rank t e)
    (hp : ∀ t, 0 ≤ p t) (hpm : (∑ t, p t) = 1)
    (hz : ∀ e, marginal p e ≤ edgeMass ed x e) :
    orderedPartCost ed x label c - (1-cliqueMass label (edgeMass ed x) c)/3 ≤
      (open Classical in ∑ t, p t * (if B.creditData.active t c then
        B.unmaskedPayment c hc x rank t else 0)) := by
  classical
  let Sub := {e : E // label e = c}
  let U := B.star ⟨c,hc⟩
  let ed' (e : Sub) := ed e.1
  let x' (e : Sub) := x e.1
  let w := ∑ e ∈ U.avoid, edgeMass ed' x' e
  let G := orderedPartCost ed x label c - (1-cliqueMass label (edgeMass ed x) c)/3
  have hx' : Feasible ed' x' := feasible_label_subtype ed x label c hx
  have hcl' (e f : Sub) : (ed' e ∩ ed' f).Nonempty := hcl e.1 f.1 (e.2.trans f.2.symm)
  have hw' : w ≤ 4/13 := U.avoiding_mass_le ed' x' hx' hcl'
  have h0 : 0 < 1/3-w := by linarith only [hw']
  have ha := B.active_probability c hc x p hp hpm hx hz hmin
  dsimp only at ha
  rw [B.avoiding_mass_equal c hc] at ha
  have HM : (∑ e, edgeMass ed' x' e) = cliqueMass label (edgeMass ed x) c :=
    clique_mass_label_subtype ed x label c
  have HC : cliqueCost ed' x' = orderedPartCost ed x label c :=
    ordered_cost_label_subtype ed x label c
  have hdouble (t : Finset E) (h₂ : (B.double t c).isSome = true) : U.two.card = 4 := by
    obtain ⟨g,hg⟩ := (B.double_iff t c).mp h₂
    obtain ⟨hc',H⟩ := hg.1
    exact H
  have hy (e : E) : 0 ≤ edgeMass ed x e :=
    mul_nonneg (div_nonneg zero_le_one (rankFactor_pos (by have H := hmin e; omega)).le) (hx.1 e)
  apply activated_deficit_paid p (fun t => B.creditData.active t c)
    (B.unmaskedPayment c hc x rank) G (1/3-w) h0 hp ha
  · intro t _
    unfold RetainedStarCatalogue.unmaskedPayment
    have hnon : 0 ≤ (∑ e ∈ U.avoid, edgeMass ed x e.1) :=
      Finset.sum_nonneg (fun e _ => hy e.1)
    have H : 0 ≤ (∑ e ∈ U.two, rankCredit (rank t e.val) * edgeMass ed x e.val) :=
      Finset.sum_nonneg (fun e _ => mul_nonneg (rankCredit_nonneg (by have K := hrank t e.val; omega)) (hy e.val))
    apply add_nonneg
    · apply add_nonneg H
      split
      · exact mul_nonneg (by norm_num) hnon
      · exact le_rfl
    · exact U.localResidual_nonneg _ _
  · intro t _
    have H := U.localResidual_pays x' (fun e => rank t e.1) _ hx' hcl'
      (fun e _ => hrank t e.1) (hdouble t)
    dsimp only at H
    rw [HC,HM] at H
    exact H

#print axioms RetainedStarCatalogue.local_deficit_cleared
end
end FKS
