import Suite.FranklV10MaskedStatement
import Suite.FranklV10MaskedInfoCost
import Suite.FranklV10MaskedInfoConditional
import Suite.FranklV10MaskedKLSum

namespace FranklV10MaskedRegularForecast
open Finset Set FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedConcreteTotal
open FranklV10MaskedCoarsen FranklV10MaskedCoarsenTower FranklV10MaskedInfoCost FranklV10MaskedInfoDigit
open FranklV10MaskedInfoLocal FranklV10MaskedWorld FranklV10MaskedWorldMaskEntropy
open FranklV10MaskedStatement FranklV10MaskedWorldExpect FranklV10MaskedSiteTower
noncomputable section
variable {U V : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

def fixedRead (X : Words U) (n : ℕ) : Reading X.bit n where
  answer := X.bit
  chooseSite := fun k _ => k
  order := fun _ => Equiv.refl _
  choose_eq := fun _ _ => rfl
  answer_eq := fun _ _ => rfl
  decode := historyDigit n
  decode_eq := fun u k => historyDigit_trace X.bit u k.isLt

def baseMass (X : Words U) (k : ℕ) :=
  fiberMass X.support X.mass (trace X.bit k)
def successMass (X : Words U) (k : ℕ) :=
  fiberMass (X.support.filter (fun u => X.bit u k=true)) X.mass (trace X.bit k)
def forecast (X : Words U) (k : ℕ) (a : History k) := successMass X k a/baseMass X k a

theorem baseMass_probability (X : Words U) (k : ℕ) : (∑ a : History k,baseMass X k a)=1 := by
  rw [← X.prob]
  exact sum_fiberwise_of_maps_to
    (show X.support.toSet.MapsTo (trace X.bit k) (univ : Finset (History k)) by intro _ _; simp) X.mass

theorem baseMass_nonneg (X : Words U) (k : ℕ) (a : History k) : 0≤baseMass X k a :=
  mass_nonneg _ _ _ _ X.nn

theorem forecast_unit (X : Words U) (k : ℕ) (a : History k) : forecast X k a∈Icc (0:ℝ) 1 :=
  FranklV10MaskedTower.posterior_unit (baseMass_nonneg X k a)
    (mass_nonneg _ _ _ _ (fun u hu => X.nn u (mem_filter.mp hu).1))
    (mass_mono _ _ _ _ _ X.nn (filter_subset _ _))

theorem base_mul_forecast (X : Words U) (k : ℕ) (a : History k) :
    baseMass X k a*forecast X k a=successMass X k a := by
  unfold forecast
  by_cases hm : baseMass X k a=0
  · have h₀ : 0≤successMass X k a := mass_nonneg _ _ _ _ (fun u hu => X.nn u (mem_filter.mp hu).1)
    have hl : successMass X k a≤baseMass X k a := mass_mono _ _ _ _ _ X.nn (filter_subset _ _)
    have he := le_antisymm (hl.trans (le_of_eq hm)) h₀
    simp [hm,he]
  · field_simp

theorem mean_forecast_eq_rate (X : Words U) (k : ℕ) :
    (∑ a : History k,baseMass X k a*forecast X k a)=siteRate X.support X.mass X.bit k := by
  simp_rw [base_mul_forecast]
  exact sum_fiberwise_of_maps_to
    (show (X.support.filter (fun u => X.bit u k=true)).toSet.MapsTo (trace X.bit k)
      (univ : Finset (History k)) by intro _ _; simp) X.mass

theorem fixed_forecasts_chain (X : Words U) (n : ℕ) :
    prefixEntropy X.support X.mass X.bit n=
      ∑ k∈range n,∑ a : History k,baseMass X k a*bitEntropy (forecast X k a) := by
  rw [concrete_entropy_chain X.support X.mass X.bit X.nn X.prob]
  simp only [forecast,baseMass,successMass]
  simp_rw [FranklV10MaskedInformation.fiber_appended]
  simp only [FranklV10MaskedInformation.fiber_prefix]

theorem full_entropy_chain (Y : Words V) (n : ℕ) :
    prefixEntropy Y.support Y.mass Y.bit n=∑ k : Fin n,fullEntropy Y k := by
  rw [fixed_forecasts_chain Y n,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  let f := trace Y.bit k
  let h := fun a => bitEntropy (forecast Y k a)
  change (∑ a : History k,baseMass Y k a*h a)=∑ v∈Y.support,Y.mass v*h (f v)
  rw [← sum_fiberwise_of_maps_to (show Y.support.toSet.MapsTo f (univ : Finset (History k)) by intro _ _; simp)
    (fun v => Y.mass v*h (f v))]
  apply sum_congr rfl
  intro a _
  unfold baseMass fiberMass
  rw [sum_mul]
  apply sum_congr rfl
  intro v hv
  have hh : f v=a := (mem_filter.mp hv).2
  rw [hh]

theorem expected_rate_cost (X : Words U) (Y : Words V) (n : ℕ) :
    (∑ u∈X.support,X.mass u*bitCost X Y n u) =
      ∑ i : Fin n,siteRate X.support X.mass X.bit i*bitEntropy (siteRate Y.support Y.mass Y.bit i) := by
  simp_rw [bitCost,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  let F := bitEntropy (siteRate Y.support Y.mass Y.bit k)
  change (∑ u∈X.support,X.mass u*(if X.bit u k=true then F else 0)) =
    (∑ u∈X.support.filter (fun u => X.bit u k=true),X.mass u)*F
  rw [sum_mul,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases h : X.bit u k=true <;> simp [h]

end
end FranklV10MaskedRegularForecast
#print axioms FranklV10MaskedRegularForecast.mean_forecast_eq_rate
#print axioms FranklV10MaskedRegularForecast.full_entropy_chain
