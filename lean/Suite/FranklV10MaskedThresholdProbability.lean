import Suite.FranklV10MaskedThresholdActual
import Suite.FranklV10MaskedInformation

namespace FranklV10MaskedThresholdProbability
open Finset Set FranklV10MaskedThreshold FranklV10MaskedThresholdProcess FranklV10MaskedThresholdActual
open FranklV10MaskedConcreteChain FranklV10MaskedCoarsen FranklV10MaskedCoarsenTower FranklV10MaskedInformation
noncomputable section
variable {W : Type*}

theorem pair_mass_nonneg (x : (k : ℕ)→History k→ℝ) (b : ℕ→ℝ)
    (hx : ∀ k u,x k u∈Icc (0:ℝ) 1) (hb : ∀ k,b k∈Icc (0:ℝ) 1)
    (k : ℕ) (u v : History k) : 0≤samplePair x b k u v := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih =>
    exact mul_nonneg (ih u.1 v.1) (thresholdCell_nonneg (hx k u.1).1 (hx k u.1).2
      (hb k).1 (hb k).2 u.2 v.2)

theorem nextForecast_unit (S : Finset W) (p : W→ℝ) (bit : W→ℕ→Bool)
    (hn : ∀ w∈S,0≤p w) (k : ℕ) (u : History k) :
    nextForecast S p bit k u∈Icc (0:ℝ) 1 := by
  classical
  unfold nextForecast
  rw [← fiber_prefix,← fiber_appended]
  exact FranklV10MaskedTower.posterior_unit (mass_nonneg _ _ _ _ hn)
    (mass_nonneg _ _ _ _ (fun w hw => hn w (mem_filter.mp hw).1))
    (mass_mono _ _ _ _ _ hn (filter_subset _ _))

/-- The actual sequential joint law is nonnegative and normalized for
any threshold schedule in [0,1], with no assumptions on dependence
between the input's coordinates. -/
theorem actual_joint_is_probability (S : Finset W) (p : W→ℝ) (bit : W→ℕ→Bool)
    (hn : ∀ w∈S,0≤p w) (hp : ∑ w∈S,p w=1) (b : ℕ→ℝ)
    (hb : ∀ k,b k∈Icc (0:ℝ) 1) (k : ℕ) :
    (∀ u v : History k,0≤samplePair (nextForecast S p bit) b k u v) ∧
    (∑ u : History k,∑ v : History k,samplePair (nextForecast S p bit) b k u v)=1 := by
  classical
  refine ⟨pair_mass_nonneg _ _ (nextForecast_unit S p bit hn) hb k,?_⟩
  simp_rw [(actual_joint_threshold_laws S p bit hn hp b k).1,← fiber_prefix]
  rw [← hp]
  exact sum_fiberwise_of_maps_to
    (show S.toSet.MapsTo (trace bit k) (univ : Finset (History k)) by intro _ _; simp) p

end
end FranklV10MaskedThresholdProbability
#print axioms FranklV10MaskedThresholdProbability.actual_joint_is_probability
