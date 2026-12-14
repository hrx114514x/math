import Suite.FKSGroupGainClipExternal
import Suite.FKSHigh

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Clipping at the ordinary target preserves a genuine fractional
feasible point, not merely a vector of coordinate inequalities. -/
theorem gain_clip_is_fractional_image (ed : E→Finset V) (x z : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : Feasible ed x) (hz : ∀ e,0≤z e) :
    ∃ x' : E→ℝ,Feasible ed x' ∧ (∀ e,x' e≤x e) ∧
      ∀ e,edgeMass ed x' e=min (edgeMass ed x e) (z e) := by
  let w (e : E) := min (edgeMass ed x e) (z e)
  let x' (e : E) := w e/discount (ed e).card
  have hd (e : E) : 0<discount (ed e).card :=
    div_pos one_pos (rankFactor_pos (hne e).card_pos)
  have hw (e : E) : 0≤w e := le_min (mul_nonneg (hd e).le (hx.1 e)) (hz e)
  have hX (e : E) : x' e≤x e := by
    apply (div_le_iff₀ (hd e)).mpr
    simpa only [edgeMass,mul_comm (x e)] using min_le_left (edgeMass ed x e) (z e)
  refine ⟨x',⟨fun e => div_nonneg (hw e) (hd e).le,fun v => ?_⟩,hX,?_⟩
  · exact (Finset.sum_le_sum (fun e _ => hX e)).trans (hx.2 v)
  · intro e
    change discount (ed e).card*(w e/discount (ed e).card)=w e
    rw [mul_div_cancel₀ _ (hd e).ne']

#print axioms gain_clip_is_fractional_image
end
end FKS
