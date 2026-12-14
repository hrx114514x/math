import Suite.FranklV10MaskedWorldHard

namespace FranklV10MaskedWorldGain
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedWorld FranklV10MaskedWorldHard
open FranklV10MaskedTower FranklV10MaskedBase FranklV10MaskedSiteTower
noncomputable section
variable {U V : Type*}

/-- The entropy gain in the masked-prefix comparison is nonnegative
term by term, on the actual posterior cell weights. -/
theorem gain_nonneg (X : Words U) (Y : Words V) (n : ℕ) : 0≤gain X Y n := by
  unfold gain
  apply sum_nonneg
  intro j hj
  by_cases hP : outer X Y j=0
  · simp [hP]
  have hmn (v : V) (hv : v∈atomCell Y j) : 0≤Y.mass v := Y.nn v (atom_support Y j hv)
  have hc₀ : 0≤cellMass Y j := sum_nonneg hmn
  have hne : cellMass Y j≠0 := by
    intro he
    exact hP (by simp [outer,he])
  have hc : 0<cellMass Y j := lt_of_le_of_ne hc₀ (Ne.symm hne)
  have hq (v : V) (hv : v∈atomCell Y j) : qCell Y j v∈Icc (0:ℝ) (Y.mass v) := by
    obtain ⟨h₀,h₁⟩ := fullForecast_unit Y.support Y.mass Y.bit j.1 v Y.nn
    exact ⟨mul_nonneg (hmn v hv) h₀,mul_le_of_le_one_right (hmn v hv) h₁⟩
  obtain ⟨hwn,hwt⟩ := posterior_normalized (atomCell Y j) Y.mass hmn hc
  have hv (v : V) (hv : v∈atomCell Y j) : yForecast Y j v∈Icc (0:ℝ) 1 :=
    posterior_unit (hmn v hv) (hq v hv).1 (hq v hv).2
  have hz := posterior_tower (atomCell Y j) Y.mass (qCell Y j) hmn
    (fun v hv => (hq v hv).1) (fun v hv => (hq v hv).2)
  have hJ := bit_entropy_concave.le_map_sum hwn hwt hv
  simp only [smul_eq_mul] at hJ
  change (∑ v∈atomCell Y j,w Y j v*bitEntropy (yForecast Y j v))≤
    bitEntropy (∑ v∈atomCell Y j,(Y.mass v/(∑ u∈atomCell Y j,Y.mass u))*(qCell Y j v/Y.mass v)) at hJ
  rw [hz] at hJ
  exact mul_nonneg (mul_nonneg (outer_nonneg X Y j) (forecast_unit X j).1) (sub_nonneg.mpr hJ)

end
end FranklV10MaskedWorldGain
#print axioms FranklV10MaskedWorldGain.gain_nonneg
