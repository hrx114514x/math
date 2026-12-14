import Suite.FranklHeldOrientationFinite
import Suite.FranklV22YZEndpointSharpActual

namespace FranklHeldOrientationPoolAverage
open scoped BigOperators
open FranklHeldOrientationFinite
open Finset
noncomputable section

theorem equal_marginal_share {S : Type*} [Fintype S] (s₀ : S) (D : S→ℝ)
    (same : ∀ s,D s=D s₀) (budget : ℝ) (H : (∑ s,D s)≤budget) :
    D s₀≤budget/(Fintype.card S:ℝ) := by
  haveI : Nonempty S := ⟨s₀⟩
  have C : (0:ℝ)<(Fintype.card S:ℝ) := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ C).2
  simpa only [same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] using H

theorem native_push_eq_gibbs {A B : Type*} [Fintype A] [DecidableEq B] (f : A→B) (p : A→ℝ) :
    push f p = FranklV22YZEndpointGibbs.push f p := by
  classical
  funext b
  unfold push FranklV22YZEndpointGibbs.push
  apply Finset.sum_congr
  · ext a; simp
  · simp

end
end FranklHeldOrientationPoolAverage
#print axioms FranklHeldOrientationPoolAverage.equal_marginal_share
