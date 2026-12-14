import Suite.FranklV22YZExteriorHistoricalSeed
import Suite.FranklV22YZEndpointSharpActual

namespace FranklV22YZExteriorHistoricalSeed
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZEndpointSharpActual
open scoped BigOperators

noncomputable def historicalPresence (j : ℕ) (x y : ℝ) : ℝ :=
  (1-(1/2:ℝ)^j)*(x+y-x*y)+(1/2:ℝ)^j*x*y

theorem historical_seed_conditional_presence_mix (j : ℕ) (x y : ℝ) :
    (∑ b : AB,Q (1-x) (1-y) b*sourceSeedPresence j (countBit b.1 b.2)) =
    historicalPresence j x y := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool, Q, FranklV22YZEndpointBB.q,FranklV22YZEndpointBB.om,
    historicalPresence,sourceSeedPresence,countBit]
  ring

theorem historical_source_arities :
    (1-(1/2:ℝ)^2=3/4) ∧ ((1/2:ℝ)^2=1/4) ∧
      (1-(1/2:ℝ)^3=7/8) ∧ ((1/2:ℝ)^3=1/8) := by norm_num

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.historical_seed_conditional_presence_mix
