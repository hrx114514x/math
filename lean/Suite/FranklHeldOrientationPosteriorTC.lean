import Suite.FranklV22YZExteriorS4ConditionalTC
import Suite.FranklV22YZExteriorHeldOrientationEntropyReference

namespace FranklHeldOrientationPosteriorTC
open scoped BigOperators
open Finset FranklV22YZExteriorS4JPre FranklV22YZExteriorS4ConditionalInfo
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZEndpointGibbs FranklV22YZExteriorHeldReference
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg)
noncomputable section
variable {Ω V I S : Type*} [Fintype Ω] [Fintype V] [Fintype I] [Fintype S]
  [DecidableEq V] [DecidableEq I] [DecidableEq S]

theorem conditionalTC_as_weighted_posterior_product (p : Ω→ℝ)
    (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (o : Ω→V) (df : Ω) (U : Ω→I→S) :
    conditionalTC p U o = ∑ v, commonMass p o v*
      KL (categoryLaw p o df U v)
        (fun z=>∏ i,categoryLaw p o df (fun w=>U w i) v (z i)) := by
  unfold conditionalTC
  simp_rw [conditional_entropy_as_weighted_posterior p p0 p1 o df]
  rw [sum_comm,←sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  let P := categoryLaw p o df U v
  have P0 : ∀ u,0≤P u := fun u=>event_nonneg _
    ((common_law_exact_factor p o df p0 p1).2.2.1 v) _
  have B (i : I) : push (fun z=>z i) P = categoryLaw p o df (fun w=>U w i) v :=
    push_category_law p o df U v (fun z=>z i)
  have E := product_own_marginal_KL_is_TC P P0
  simp_rw [B] at E
  rw [E,mul_sub,mul_sum]

end
end FranklHeldOrientationPosteriorTC
#print axioms FranklHeldOrientationPosteriorTC.conditionalTC_as_weighted_posterior_product

