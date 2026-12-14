import Suite.PrattResumePressureCriticalSeedMass
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Pratt
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1900000

private theorem pressure_natFloor_mul_tendsto (a w : ℕ→ℝ) (L : ℝ)
    (ha : ∀ᶠ h in atTop,0≤a h) (hw : ∀ᶠ h in atTop,0≤w h)
    (T : Tendsto (fun h=>a h*w h) atTop (𝓝 L))
    (W : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun h=>(⌊a h⌋₊:ℝ)*w h) atTop (𝓝 L) := by
  have TL : Tendsto (fun h=>a h*w h-w h) atTop (𝓝 L) := by simpa using T.sub W
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' TL T ?_ ?_
  · filter_upwards [hw] with h hW
    have E := mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor (a h)).le hW
    linarith only [E,show (a h-1)*w h=a h*w h-w h by ring]
  · filter_upwards [ha,hw] with h hA hW
    exact mul_le_mul_of_nonneg_right (Nat.floor_le hA) hW

def prattCriticalWindowStart (τ : ℝ) (h : ℕ) : ℕ := ⌊(1-τ)*(h:ℝ)⌋₊
def prattCriticalWindowStep (J : ℝ) (h : ℕ) : ℕ := ⌊J*(h:ℝ)/Real.log (h:ℝ)⌋₊
def prattCriticalWindowBlocks (τ J : ℝ) (h : ℕ) : ℕ :=
  (h-prattCriticalWindowStart τ h)/prattCriticalWindowStep J h

theorem pratt_critical_literal_window_fit (τ : ℝ) (hτ0 : 0≤τ) (hτ1 : τ≤1)
    (J : ℝ) (h : ℕ) :
    prattCriticalWindowStart τ h+prattCriticalWindowBlocks τ J h*prattCriticalWindowStep J h≤h := by
  have L : prattCriticalWindowStart τ h≤h := Nat.floor_le_of_le (by
    have E := mul_le_mul_of_nonneg_right (show 1-τ≤1 by linarith) (Nat.cast_nonneg h)
    simpa only [one_mul] using E)
  have E := Nat.div_mul_le_self (h-prattCriticalWindowStart τ h) (prattCriticalWindowStep J h)
  unfold prattCriticalWindowBlocks
  omega

theorem pratt_critical_literal_window_limits (τ J : ℝ) (hτ0 : 0≤τ) (hτ1 : τ≤1) (hJ : 0<J) :
    Tendsto (fun h : ℕ=>(prattCriticalWindowStart τ h:ℝ)/(h:ℝ)) atTop (𝓝 (1-τ)) ∧
    Tendsto (fun h : ℕ=>(prattCriticalWindowStep J h:ℝ)*(Real.log (h:ℝ)/(h:ℝ))) atTop (𝓝 J) ∧
    Tendsto (fun h : ℕ=>(prattCriticalWindowBlocks τ J h:ℝ)/Real.log (h:ℝ)) atTop (𝓝 (τ/J)) := by
  have Hlog : Tendsto (fun h : ℕ=>Real.log (h:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun h : ℕ=>1/(h:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hLogInv : Tendsto (fun h : ℕ=>1/Real.log (h:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Hlog
  have hLogRat : Tendsto (fun h : ℕ=>Real.log (h:ℝ)/(h:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have EK : Tendsto (fun h : ℕ=>((1-τ)*(h:ℝ))*(1/(h:ℝ))) atTop (𝓝 (1-τ)) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ=>1-τ) atTop (𝓝 (1-τ))).congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with h hh
    have hp : (h:ℝ)≠0 := by exact_mod_cast (by omega : h≠0)
    field_simp
  have K := pressure_natFloor_mul_tendsto (fun h=>(1-τ)*(h:ℝ)) (fun h=>1/(h:ℝ))
    (1-τ) (Eventually.of_forall (fun h=>mul_nonneg (by linarith) (Nat.cast_nonneg h)))
    (Eventually.of_forall (fun _=>by positivity)) EK hInv
  have K' : Tendsto (fun h : ℕ=>(prattCriticalWindowStart τ h:ℝ)/(h:ℝ)) atTop (𝓝 (1-τ)) := by
    simpa only [prattCriticalWindowStart,mul_one_div] using K
  have EJ : Tendsto (fun h : ℕ=>(J*(h:ℝ)/Real.log (h:ℝ))*(Real.log (h:ℝ)/(h:ℝ))) atTop (𝓝 J) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ=>J) atTop (𝓝 J)).congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with h hh
    have hp : (h:ℝ)≠0 := by exact_mod_cast (by omega : h≠0)
    have l : Real.log (h:ℝ)≠0 := (Real.log_pos (by exact_mod_cast (by omega : 1<h))).ne'
    field_simp
  have JP : ∀ᶠ h : ℕ in atTop, 0≤Real.log (h:ℝ)/(h:ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with h hh
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hh)) (by positivity)
  have JA : ∀ᶠ h : ℕ in atTop,0≤J*(h:ℝ)/Real.log (h:ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with h hh
    exact div_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hh))
  have JT : Tendsto (fun h : ℕ=>(prattCriticalWindowStep J h:ℝ)*(Real.log (h:ℝ)/(h:ℝ))) atTop (𝓝 J) :=
    pressure_natFloor_mul_tendsto _ _ J JA JP EJ hLogRat
  refine ⟨K',JT,?_⟩
  have Rem : Tendsto (fun h : ℕ=>((h-prattCriticalWindowStart τ h:ℕ):ℝ)/(h:ℝ)) atTop (𝓝 τ) := by
    have T := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub K'
    have U : Tendsto (fun h : ℕ=>1-(prattCriticalWindowStart τ h:ℝ)/(h:ℝ)) atTop (𝓝 τ) := by
      simpa only [show (1:ℝ)-(1-τ)=τ by ring] using T
    apply U.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with h hh
    have hK : prattCriticalWindowStart τ h≤h := by
      have F := pratt_critical_literal_window_fit τ hτ0 hτ1 J h
      omega
    have hH : (h:ℝ)≠0 := by exact_mod_cast (by omega : h≠0)
    rw [Nat.cast_sub hK,sub_div,div_self hH]
  have EN := Rem.div JT hJ.ne'
  have NN : Tendsto (fun h : ℕ=>(((h-prattCriticalWindowStart τ h:ℕ):ℝ)/
        (prattCriticalWindowStep J h:ℝ))*(1/Real.log (h:ℝ))) atTop (𝓝 (τ/J)) := by
    apply EN.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ),JT.eventually (lt_mem_nhds hJ)] with h hh hj
    have hH : (h:ℝ)≠0 := by exact_mod_cast (by omega : h≠0)
    have hL : Real.log (h:ℝ)≠0 := (Real.log_pos (by exact_mod_cast (by omega : 1<h))).ne'
    have hJ : (prattCriticalWindowStep J h:ℝ)≠0 := by
      intro E
      change 0<(prattCriticalWindowStep J h:ℝ)*(Real.log (h:ℝ)/(h:ℝ)) at hj
      simp [E] at hj
    field_simp
    <;> ring
  have NA : ∀ᶠ h : ℕ in atTop,0≤((h-prattCriticalWindowStart τ h:ℕ):ℝ)/
      (prattCriticalWindowStep J h:ℝ) := Eventually.of_forall (fun _=>by positivity)
  have NL : ∀ᶠ h : ℕ in atTop,0≤1/Real.log (h:ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with h hh
    exact div_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hh))
  have F := pressure_natFloor_mul_tendsto _ _ (τ/J) NA NL NN hLogInv
  simpa only [Nat.floor_div_eq_div,prattCriticalWindowBlocks,mul_one_div] using F

#print axioms pratt_critical_literal_window_fit
#print axioms pratt_critical_literal_window_limits
end
end Pratt


