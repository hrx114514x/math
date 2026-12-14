import Suite.FKSSamplingActualLower

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainActualClippedDemand (ed : E→Finset V) (p : Finset E→ℝ) (x : E→ℝ) (e : E) : ℝ :=
  rankFactor (ed e).card * min (edgeMass ed x e) (marginal p e)

theorem gain_clipped_demand_exact (ed : E→Finset V) (p : Finset E→ℝ) (x : E→ℝ)
    (hr : ∀ e,1≤(ed e).card) :
    edgeMass ed (gainActualClippedDemand ed p x)=fun e=>min (edgeMass ed x e) (marginal p e) := by
  funext e
  unfold edgeMass discount gainActualClippedDemand
  field_simp [(rankFactor_pos (hr e)).ne']
  simp [edgeMass,discount,div_eq_mul_inv,mul_comm]

theorem gain_clipped_demand_feasible (ed : E→Finset V) (p : Finset E→ℝ) (x : E→ℝ)
    (hx : Feasible ed x) (hp : ∀ s,0≤p s) (hr : ∀ e,1≤(ed e).card) :
    Feasible ed (gainActualClippedDemand ed p x) := by
  constructor
  · intro e
    apply mul_nonneg (rankFactor_pos (hr e)).le
    apply le_min
    · unfold edgeMass discount
      exact mul_nonneg (one_div_nonneg.mpr (rankFactor_pos (hr e)).le) (hx.1 e)
    · unfold marginal
      exact Finset.sum_nonneg fun s _=>by split <;> simp [hp]
  · intro v
    apply le_trans _ (hx.2 v)
    apply Finset.sum_le_sum
    intro e _
    have H := mul_le_mul_of_nonneg_left (min_le_left (edgeMass ed x e) (marginal p e)) (rankFactor_pos (hr e)).le
    rw [show rankFactor (ed e).card*edgeMass ed x e=x e by
      unfold edgeMass discount
      field_simp [(rankFactor_pos (hr e)).ne']] at H
    exact H

#print axioms gain_clipped_demand_exact
#print axioms gain_clipped_demand_feasible
end
end FKS
