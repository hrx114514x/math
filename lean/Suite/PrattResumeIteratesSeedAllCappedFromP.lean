import Suite.PrattResumeIteratesSeedGlobalConeFromPBV
import Suite.PrattResumeIteratesSeedLiteralCapBound

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 7500000


theorem pratt_iterates_seed_open_parameters (m δ : ℝ)
    (hm : 0<m) (hδ : 0≤δ) (hF : δ<m*(1-Real.log m)) :
    ∃ η γ lo hi : ℝ, 0<η ∧ η<1/6 ∧ 0<γ ∧ γ≤1 ∧ 0<lo ∧ lo<m ∧ m<(1-3*η)*hi ∧ lo<hi ∧
      δ<(1-3*η)*γ ∧ γ<lo*(1-Real.log lo) ∧ γ<hi*(1-Real.log hi) := by
  let f (x : ℝ) := x*(1-Real.log x)
  let γ := (δ+f m)/2
  change δ<f m at hF
  have hγd : δ<γ := by dsimp only [γ]; linarith
  have hγF : γ<f m := by dsimp only [γ]; linarith
  have hγ : 0<γ := hδ.trans_lt hγd
  have hFm : f m≤1 := by
    have H := Real.log_le_sub_one_of_pos (show 0<1/m by positivity)
    rw [Real.log_div (by norm_num) hm.ne',Real.log_one,zero_sub] at H
    have HH := mul_le_mul_of_nonneg_right H hm.le
    rw [sub_mul,show (1/m)*m=1 by field_simp [hm.ne'],one_mul] at HH
    dsimp only [f]
    nlinarith only [HH]
  have hγ1 : γ≤1 := hγF.le.trans hFm
  have hCont : ContinuousAt f m :=
    continuousAt_id.mul (continuousAt_const.sub (Real.continuousAt_log hm.ne'))
  have hNear : ∀ᶠ x : ℝ in 𝓝 m, γ<f x := (show Tendsto f (𝓝 m) (𝓝 (f m)) from hCont).eventually (lt_mem_nhds hγF)
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp hNear
  let ρ := min (r/2) (m/2)
  let lo := m-ρ
  let hi := m+ρ
  have hρ : 0<ρ := lt_min (by positivity) (by positivity)
  have hρr : ρ<r := (min_le_left _ _).trans_lt (by linarith)
  have hρm : ρ<m := (min_le_right _ _).trans_lt (by linarith)
  have hlo : 0<lo := sub_pos.mpr hρm
  have hlm : lo<m := by dsimp only [lo]; linarith
  have hmh : m<hi := by dsimp only [hi]; linarith
  have hhi : 0<hi := hm.trans hmh
  have hFlo : γ<f lo := hR (by
    rw [Real.dist_eq,show lo-m= -ρ by dsimp only [lo]; ring,abs_neg,abs_of_pos hρ]
    exact hρr)
  have hFhi : γ<f hi := hR (by
    rw [Real.dist_eq,show hi-m=ρ by dsimp only [hi]; ring,abs_of_pos hρ]
    exact hρr)
  let η := min (1/12:ℝ) (min ((γ-δ)/(6*γ)) ((hi-m)/(6*hi)))
  have hη : 0<η := lt_min (by norm_num) (lt_min
    (div_pos (sub_pos.mpr hγd) (by positivity)) (div_pos (sub_pos.mpr hmh) (by positivity)))
  have hη1 : η<1/6 := (min_le_left _ _).trans_lt (by norm_num)
  have hηG : η≤(γ-δ)/(6*γ) := (min_le_right _ _).trans (min_le_left _ _)
  have hηm : η≤(hi-m)/(6*hi) := (min_le_right _ _).trans (min_le_right _ _)
  have hδΓ := (le_div_iff₀ (show 0<6*γ by positivity)).mp hηG
  have hmΓ := (le_div_iff₀ (show 0<6*hi by positivity)).mp hηm
  have hMarginδ : δ<(1-3*η)*γ := by nlinarith only [hδΓ,hγd]
  have hMarginm : m<(1-3*η)*hi := by nlinarith only [hmΓ,hmh]
  exact ⟨η,γ,lo,hi,hη,hη1,hγ,hγ1,hlo,hlm,hMarginm,hlm.trans hmh,hMarginδ,hFlo,hFhi⟩

/-- Actual capped local density of the manuscript, at each m in its
full positive region, and with no remaining moment or seed inputs. -/
theorem pratt_iterates_capped_density_from_P_BV
    (hP : PrattProgressionP) (hBV : PrattIteratesDyadicBV) (m δ D : ℝ)
    (hm : 0<m) (hδ : 0≤δ) (hF : δ<m*(1-Real.log m)) :
    ∃ η a b : ℝ,0<η ∧ η<1/6 ∧ 0<a ∧ a<m ∧ m<b ∧
      PrattIteratesCappedDyadDensity η δ D (fun x=>a<x ∧ x<b) := by
  obtain ⟨η,γ,lo,hi,hη,hη1,hγ,hγ1,hlo,hlm,hMarginm,hlohi,hMarginδ,hFlo,hFhi⟩ :=
    pratt_iterates_seed_open_parameters m δ hm hδ hF
  obtain ⟨a,b,ha,ham,hmb,_,hCap⟩ :=
    pratt_iterates_capped_from_literal_dyadic_induction_bounded η δ γ m lo hi D
      hη.le hη1 hlo hlm hMarginm hγ hMarginδ
  exact ⟨η,a,b,hη,hη1,ha,ham,hmb,hCap (pratt_seed_global_dyadic_cone_from_P_BV hP hBV η δ γ lo hi D
    (fun x=>a<x ∧ x<b) hη hδ hγ hγ1 hlo hlohi hFlo hFhi)⟩

#print axioms pratt_iterates_capped_density_from_P_BV
end
end Pratt
