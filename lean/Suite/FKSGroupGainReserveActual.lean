import Suite.FKSGroupGainClipLedger
import Suite.FKSExpectation

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainLinkReserve (ed : E→Finset V) (H : Finset E) (r : E→E→ℝ) (e f : E) : ℝ :=
  if e∈H ∧ f∈H ∧ e≠f ∧ ¬Disjoint (ed e) (ed f) then r e f else 0

/-- The discounted static reserve on actual independent sampled
high links is covered by the deterministic weighted clique reserve. -/
theorem gain_sampled_reserve_covered
    (ed : E→Finset V) (H : Finset E) (r : E→E→ℝ)
    (p : Finset E→ℝ) (hp : Law ed p) (y : E→ℝ) (ω : ℝ)
    (hω0 : 0≤ω) (hω : ω≤1/10^28)
    (hr : ∀ e f,0≤r e f) (hy : ∀ e∈H,0≤y e)
    (hEnv : ∀ e∈H,marginal p e≤(1+ω)*y e) :
    (∑ s, ∑ t,p s*p t*(∑ e∈s,∑ f∈t,(99/100)*gainLinkReserve ed H r e f))≤
      ∑ e,∑ f,min (y e) (marginal p e)*min (y f) (marginal p f)*gainLinkReserve ed H r e f := by
  classical
  rw [expected_independent_links]
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro f _
  unfold gainLinkReserve
  split
  · rename_i hm
    have hz (g : E) : 0≤marginal p g := by
      unfold marginal
      exact Finset.sum_nonneg (fun s _ => by split <;> simp [hp.1])
    have HB := gain_clipped_pair_static_reserve _ _ _ _ _ (hz e) (hz f)
      (hy e hm.1) (hy f hm.2.1) hω0 hω (hEnv e hm.1) (hEnv f hm.2.1)
    calc
      _ = ((99/100)*(marginal p e*marginal p f))*r e f := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right HB (hr e f)
  · simp

#print axioms gain_sampled_reserve_covered
end
end FKS
