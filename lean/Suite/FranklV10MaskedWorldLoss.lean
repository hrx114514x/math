import Suite.FranklV10MaskedWorldHard

namespace FranklV10MaskedWorldLoss
open Finset Set Real FranklV10MaskedConcreteChain FranklV10MaskedCoarsen FranklV10MaskedTraceProduct
open FranklV10MaskedWorld FranklV10MaskedWorldHard FranklV10MaskedSiteTower
noncomputable section
variable {U V : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

theorem left_forecast_expectation (X : Words U) (Y : Words V) (n : ℕ) (f : Fin n→ℝ→ℝ) :
    (∑ j : Cell n,outer X Y j*f j.1 (xForecast X j)) =
    ∑ k : Fin n,∑ u∈X.support,X.mass u*f k (fullForecast X.support X.mass X.bit k u) := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  let M := fiberMass X.support X.mass (trace X.bit k)
  let Q := fiberMass (X.support.filter (fun u => X.bit u k=true)) X.mass (trace X.bit k)
  let W := fun a b : History k => fiberMass Y.support Y.mass (fun v => zipHistory k a (trace Y.bit k v)) b
  let g := fun a => f k (Q a/M a)
  change (∑ a : History k,∑ b : History k,M a*W a b*g a)=_
  have hW (a : History k) : (∑ b : History k,W a b)=1 := by
    rw [← Y.prob]
    exact sum_fiberwise_of_maps_to
      (show Y.support.toSet.MapsTo (fun v => zipHistory k a (trace Y.bit k v)) (univ : Finset (History k)) by intro _ _; simp) Y.mass
  have he (a b : History k) : M a*W a b*g a=(M a*g a)*W a b := by ring
  simp_rw [he,← mul_sum,hW,mul_one]
  have hg := sum_fiberwise_of_maps_to
    (show X.support.toSet.MapsTo (trace X.bit k) (univ : Finset (History k)) by intro _ _; simp)
    (fun u => X.mass u*g (trace X.bit k u))
  change (∑ a : History k,M a*g a)=∑ u∈X.support,X.mass u*g (trace X.bit k u)
  rw [← hg]
  apply sum_congr rfl
  intro a _
  change M a*g a = ∑ u∈X.support.filter (fun u => trace X.bit k u=a),X.mass u*g (trace X.bit k u)
  unfold M fiberMass
  rw [sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [(mem_filter.mp hu).2]

/-- Exact original soft penalty A′ as a marginal first-input expectation. -/
theorem soft_loss_is_marginal (X : Words U) (Y : Words V) (n : ℕ) (a b : ℝ) :
    softLoss X Y n a b =
      ∑ k : Fin n, ∑ u∈X.support,X.mass u*(let x := fullForecast X.support X.mass X.bit k u
        x*((log 2)*(b*max (a-x) 0/(1-b*x)))) := by
  have he := left_forecast_expectation X Y n (fun _ x => x*((log 2)*(b*max (a-x) 0/(1-b*x))))
  simpa only [softLoss,mul_assoc] using he

/-- Exact original hard penalty A as a marginal first-input expectation. -/
theorem hard_loss_is_marginal (X : Words U) (Y : Words V) (n : ℕ) (a : ℝ) :
    hardLoss X Y n a =
      ∑ k : Fin n, ∑ u∈X.support,X.mass u*(let x := fullForecast X.support X.mass X.bit k u
        x*(if x<a then log 2 else 0)) := by
  have he := left_forecast_expectation X Y n (fun _ x => x*(if x<a then log 2 else 0))
  simpa only [hardLoss,mul_assoc] using he

end
end FranklV10MaskedWorldLoss
#print axioms FranklV10MaskedWorldLoss.soft_loss_is_marginal
#print axioms FranklV10MaskedWorldLoss.hard_loss_is_marginal
