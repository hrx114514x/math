import Suite.FKSGroupGainTheorem
import Suite.FKSGroupGainStrictRecursive

namespace FKS
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- On a positive basic support, one and the same law meets the
uniform cubic no-plane gains and strictly improves every ordinary
target outside the fully saturated planes. -/
theorem gain_cubic_positive_basic_strict (ed : E→Finset V) (x : E→ℝ)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (hr : ∀ e,2≤(ed e).card) :
    ∃ p : Finset E→ℝ,Law ed p ∧
      (∀ e,edgeMass ed x e≤marginal p e) ∧
      (∀ e,¬HasPositiveLiteralPlane ed x e →
        (1+(1/10^28)/((ed e).card:ℝ)^3)*edgeMass ed x e≤marginal p e) ∧
      (∀ e,¬GainSupportedSaturatedPlane ed x e→edgeMass ed x e<marginal p e) := by
  classical
  obtain ⟨w,hw⟩ := gain_positive_basic_rational ed x hx hxp
  obtain ⟨p,hp,hMarg,hStrict⟩ := gain_basic_recursive_law_strict gain_rank_rigidity_certificate
    V E ed x w hw hx hxp hr
  refine ⟨p,hp,?_,?_,hStrict⟩
  · intro e
    apply le_trans _ (hMarg e)
    unfold noPlaneGainCoefficient edgeMass
    apply mul_le_mul_of_nonneg_right _ (hx.1.1 e)
    split
    · have H : (0:ℝ)≤(1/10^28)/((ed e).card:ℝ)^3 := by positivity
      exact le_mul_of_one_le_right (sampling_discount_nonneg ((by decide : 1≤2).trans (hr e))) (by linarith only [H])
    · exact (mul_one _).symm.le
  · intro e h
    have H := hMarg e
    rw [noPlaneGainCoefficient,if_pos ⟨hr e,h⟩] at H
    unfold edgeMass
    convert H using 1
    ring

#print axioms gain_cubic_positive_basic_strict
end
end FKS
