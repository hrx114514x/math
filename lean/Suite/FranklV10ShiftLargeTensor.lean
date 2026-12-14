import Suite.FranklV10ShiftLimit
import Suite.FranklV10ShiftMarkers

namespace FranklV10ShiftLargeTensor
open Filter FranklV10ShiftMarkers

theorem eventually_marker_parameters {c : ℝ} (hc : 0<c) (hc' : c<1/2) (n : ℕ) :
    ∀ᶠ k : ℕ in atTop, 0<k ∧ 0≤1-(n:ℝ)/(k:ℝ)^2 ∧
      ∀ p : ℝ, 0≤p → p≤c-c/(2*(k:ℝ)) →
      2*(1/(k:ℝ)^2)≤bump c p ∧ 2*bump c p≤1 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (4/c)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (n+1),eventually_gt_atTop (0:ℕ)]
    with k hMk hNk hk
  have hk₀ : 0<(k:ℝ) := by exact_mod_cast hk
  have hk₁ : 1≤(k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have hn : (n:ℝ)≤(k:ℝ) := by exact_mod_cast (show n≤k by omega)
  have hpw : (k:ℝ)≤(k:ℝ)^2 := by nlinarith [mul_nonneg hk₀.le (sub_nonneg.mpr hk₁)]
  have h4 : 4/c≤(k:ℝ) := hM.le.trans (by exact_mod_cast hMk)
  have h4' := (div_le_iff₀ hc).mp h4
  refine ⟨hk,sub_nonneg.mpr ((div_le_one (by positivity)).mpr (hn.trans hpw)),?_⟩
  intro p hp hpc
  have hpc' : p≤c := hpc.trans (sub_le_self _ (by positivity))
  have hb := bump_valid (show c<1 by linarith) hp hpc'
  have hbl := bump_lower_from_slack (show c<1 by linarith) hp
    (show 0≤c/(2*(k:ℝ)) by positivity) hpc
  have he : 2*(1/(k:ℝ)^2)≤c/(2*(k:ℝ)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg hk₀.le (sub_nonneg.mpr h4')]
  exact ⟨he.trans hbl,by linarith [hb.2.1]⟩

end FranklV10ShiftLargeTensor
#print axioms FranklV10ShiftLargeTensor.eventually_marker_parameters
