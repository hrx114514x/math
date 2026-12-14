import Suite.FKSGroupGainReservedDeletion

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainReservedExcess (ed : E→Finset V) (x : E→ℝ) : ℝ :=
  gainReservedCliqueCost ed x-(1-(∑ e,edgeMass ed x e))/3

/-- The adaptive retained-star surcharge: retain the full original
excess, replacing temporarily deleted rank-two clients only in the
post-activation calculation. The payment uses the exact deleted mass
or its uniform 26-factor upper bound. -/
theorem gain_reserved_adaptive_deletion_pay
    (ed : E→Finset V) (x : E→ℝ) (drop : Finset E) (p₀ C : ℝ)
    (hx : Feasible ed x) (hdrop : ∀ e∈drop,(ed e).card=2)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty)
    (hr : ∀ e,1≤(ed e).card)
    (hp₀ : 1/39≤p₀)
    (hAfter : gainReservedExcess ed (fun e => if e∈drop then 0 else x e) ≤ p₀*C) :
    gainReservedExcess ed x≤p₀*(C+26*(∑ e∈drop,edgeMass ed x e)) := by
  have H := gain_reserved_clique_two_deletion_excess ed x drop hx hdrop hcl
  dsimp only at H
  change gainReservedExcess ed x ≤ gainReservedExcess ed _+
    (2/3)*(∑ e∈drop,edgeMass ed x e) at H
  have hMass : 0≤∑ e∈drop,edgeMass ed x e :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (star_discount_nonneg (hr e)) (hx.1 e))
  have H26 : (2/3:ℝ)≤26*p₀ := by linarith only [hp₀]
  have HB := mul_le_mul_of_nonneg_right H26 hMass
  nlinarith only [H,hAfter,HB]

#print axioms gain_reserved_adaptive_deletion_pay
end
end FKS
