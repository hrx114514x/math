import Suite.FKSRetainBudgetLaw
import Suite.FKSPartition

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C]
attribute [local instance] Classical.propDecidable

/-- The retained parts and their candidate leaf vertices are fixed before
drawing the second matching. The choice of double-cover may depend on it. -/
structure RetainedCreditData (ed : E → Finset V) (label : E → C) where
  center : C → V
  isLeaf : E → Prop
  leaf : E → V
  avoids : E → Prop
  leaf_edge : ∀ e, isLeaf e → (ed e).card = 2 ∧
    ({center (label e),leaf e} : Finset V) = ed e
  avoids_center : ∀ f, avoids f → 3 ≤ (ed f).card ∧ center (label f) ∉ ed f
  doubleCover : Finset E → C → Option E
  doubleCover_spec : ∀ t c g, doubleCover t c = some g →
    g ∈ t ∧ (ed g).card = 2 ∧
      ∃ e₁ e₂, isLeaf e₁ ∧ isLeaf e₂ ∧ label e₁ = c ∧ label e₂ = c ∧
        leaf e₁ ∈ ed g ∧ leaf e₂ ∈ ed g ∧ leaf e₁ ≠ leaf e₂

variable {ed : E → Finset V} {label : E → C}

def RetainedCreditData.active (D : RetainedCreditData ed label) (t : Finset E) (c : C) : Prop :=
  ∀ g ∈ t, label g ≠ c ∧ D.center c ∉ ed g

/-- The rank excess sees rank-two partners with zero credit. Removing these
zero terms leaves only uniquely oriented mixed-rank pairs. -/
def RetainedCreditData.rankEvent (D : RetainedCreditData ed label)
    (t : Finset E) (e g : E) : Prop :=
  D.isLeaf e ∧ D.active t (label e) ∧ g ∈ t ∧ D.leaf e ∈ ed g ∧ 3 ≤ (ed g).card

def RetainedCreditData.intersectionEvent (D : RetainedCreditData ed label)
    (t : Finset E) (g f : E) : Prop :=
  D.avoids f ∧ D.active t (label f) ∧ D.doubleCover t (label f) = some g

theorem RetainedCreditData.rank_payable
    (D : RetainedCreditData ed label) (t : Finset E) (e g : E)
    (h : D.rankEvent t e g) : mixedExternalBudget ed label e g := by
  obtain ⟨hl,ha,hg,hleaf,hr⟩ := h
  obtain ⟨h2,hform⟩ := D.leaf_edge e hl
  have hv : D.leaf e ∈ ed e := by rw [← hform]; simp
  have hcard := Finset.card_pos.mpr (show (ed e ∩ ed g).Nonempty from
    ⟨D.leaf e, Finset.mem_inter.mpr ⟨hv, hleaf⟩⟩)
  exact ⟨h2,hr,Ne.symm (ha g hg).1,by unfold overlap; exact_mod_cast hcard⟩

/-- An avoiding edge in a clique must hit each of its own star's leaves.
Thus a selected two-edge covering two distinct leaves supplies two actual
intersection points with every avoiding edge in that clique. -/
theorem RetainedCreditData.intersection_payable
    (D : RetainedCreditData ed label) (hcl : CliquePartition ed label)
    (t : Finset E) (g f : E) (h : D.intersectionEvent t g f) :
    mixedExternalBudget ed label g f ∧ 2 ≤ overlap ed g f := by
  obtain ⟨hf,ha,hd⟩ := h
  obtain ⟨hg,hg2,e₁,e₂,hl₁,hl₂,hf₁,hf₂,hg₁,hg₂,hneq⟩ := D.doubleCover_spec _ _ _ hd
  obtain ⟨hf3,hforbid⟩ := D.avoids_center f hf
  have hit (e : E) (hl : D.isLeaf e) (he : label e = label f) : D.leaf e ∈ ed f := by
    obtain ⟨v,hv⟩ := hcl e f he
    have he' := (Finset.mem_inter.mp hv).1
    rw [← (D.leaf_edge e hl).2,he] at he'
    rcases (by simpa using he' : v = D.center (label f) ∨ v = D.leaf e) with hc | hc
    · exact False.elim (hforbid (hc ▸ (Finset.mem_inter.mp hv).2))
    · exact hc ▸ (Finset.mem_inter.mp hv).2
  have hs : ({D.leaf e₁, D.leaf e₂} : Finset V) ⊆ ed g ∩ ed f := by
    intro v hv
    rcases (by simpa using hv : v = D.leaf e₁ ∨ v = D.leaf e₂) with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hg₁,hit e₁ hl₁ hf₁⟩
    · exact Finset.mem_inter.mpr ⟨hg₂,hit e₂ hl₂ hf₂⟩
  have hcard := Finset.card_le_card hs
  have htwo : (2 : ℝ) ≤ overlap ed g f := by
    unfold overlap
    exact_mod_cast (by simpa [hneq] using hcard : 2 ≤ (ed g ∩ ed f).card)
  exact ⟨⟨hg2,hf3,(ha g hg).1,by linarith only [htwo]⟩,htwo⟩

theorem retained_cluster_credits_paid
    (D : RetainedCreditData ed label) (hcl : CliquePartition ed label)
    (x : E → ℝ) (p : Finset E → ℝ)
    (hmin : ∀ e, 1 ≤ (ed e).card) (hx : ∀ e, 0 ≤ x e)
    (hp : ∀ t, 0 ≤ p t) (hz : ∀ e, marginal p e ≤ edgeMass ed x e) :
    let y := edgeMass ed x
    (∑ t, p t * (∑ e, ∑ f,
        (creditRank ed y D.rankEvent t e f + creditIntersection y D.intersectionEvent t e f)))
      ≤ externalCost label ed x :=
  external_budget_pays_both_credits ed x label p D.rankEvent D.intersectionEvent hmin hx hp hz
    (fun t e f h => D.rank_payable t e f h) (fun t e f h => D.intersection_payable hcl t e f h)

#print axioms RetainedCreditData.rank_payable
#print axioms RetainedCreditData.intersection_payable
#print axioms retained_cluster_credits_paid
end
end FKS
