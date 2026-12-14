import Suite.PrattResumeIteratesSeedAntitoneGrid
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace Pratt
open Set MeasureTheory Classical
open scoped BigOperators Interval
noncomputable section
set_option maxHeartbeats 5500000

def prattSeedSpreadG (K : ℕ) (θ u : ℝ) : ℝ :=
  (Real.log (θ^K/u))^(K-1)/((K-1).factorial:ℝ)

theorem pratt_seed_spread_G_antitone {K : ℕ} {θ b a : ℝ}
    (hθ : 0<θ) (hb : 0<b) (ha : a≤θ^K) :
    AntitoneOn (prattSeedSpreadG K θ) (Icc b a) := by
  intro u hu v hv huv
  have hu0 : 0<u := hb.trans_le hu.1
  have hv0 : 0<v := hb.trans_le hv.1
  have hθK : 0<θ^K := pow_pos hθ _
  have H := div_le_div_of_nonneg_left hθK.le hu0 huv
  have F := Real.log_le_log (div_pos hθK hv0) H
  have hN : 0≤Real.log (θ^K/v) := Real.log_nonneg ((le_div_iff₀ hv0).mpr (by simpa using hv.2.trans ha))
  unfold prattSeedSpreadG
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hN F _) (by positivity)

theorem pratt_seed_spread_G_nonnegative {K : ℕ} {θ b a : ℝ}
    (hb : 0<b) (ha : a≤θ^K) (u : ℝ) (hu : u∈Icc b a) :
    0≤prattSeedSpreadG K θ u := by
  have hu0 : 0<u := hb.trans_le hu.1
  have hN : 0≤Real.log (θ^K/u) := Real.log_nonneg ((le_div_iff₀ hu0).mpr (by simpa using hu.2.trans ha))
  unfold prattSeedSpreadG
  positivity

theorem pratt_seed_spread_integrand_properties {K : ℕ} {θ b a γ : ℝ}
    (hθ : 0<θ) (hb : 0<b) (ha : a≤θ^K) (hγ : γ≤1) :
    let f := fun u : ℝ=>u^(γ-1)*prattSeedSpreadG K θ u
    ContinuousOn f (Icc b a) ∧ AntitoneOn f (Icc b a) ∧ ∀ u∈Icc b a,0≤f u := by
  dsimp only
  have hU (u : ℝ) (hu : u∈Icc b a) : 0<u := hb.trans_le hu.1
  have hF : ContinuousOn (fun u : ℝ=>u^(γ-1)) (Icc b a) :=
    continuousOn_id.rpow_const (fun u hu=>Or.inl (hU u hu).ne')
  have hG : ContinuousOn (prattSeedSpreadG K θ) (Icc b a) := by
    unfold prattSeedSpreadG
    have H : ContinuousOn (fun u : ℝ=>Real.log (θ^K/u)) (Icc b a) :=
      (continuousOn_const.div continuousOn_id (fun u hu=>(hU u hu).ne')).log
        (fun u hu=>div_ne_zero (pow_ne_zero _ hθ.ne') (hU u hu).ne')
    exact (H.pow _).div_const _
  refine ⟨hF.mul hG,?_,?_⟩
  · intro u hu v hv huv
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (hU u hu) huv (by linarith))
      (pratt_seed_spread_G_antitone hθ hb ha hu hv huv)
      (pratt_seed_spread_G_nonnegative hb ha v hv) (Real.rpow_nonneg (hU u hu).le _)
  · exact fun u hu=>mul_nonneg (Real.rpow_nonneg (hU u hu).le _)
      (pratt_seed_spread_G_nonnegative hb ha u hu)

/-- Actual original G integrand, not a generic Riemann-sum premise.
The source mesh has exact dimensions h=(log 2)/V and terminal floor. -/
theorem pratt_seed_spread_integral_mesh (K : ℕ) (θ γ b a V : ℝ)
    (hθ : 0<θ) (hγ : γ≤1) (hb : 0<b) (hba : b≤a) (ha : a≤θ^K) (hV : 0<V) :
    let h := Real.log 2/V
    let n := ⌊(a-b)/h⌋₊
    let f := fun u : ℝ=>u^(γ-1)*prattSeedSpreadG K θ u
    (∫ u in b..a,f u)-h*f b ≤ h*(∑ i∈Finset.range n,f (b+((i:ℝ)+1)*h)) := by
  dsimp only
  let h := Real.log 2/V
  let n := ⌊(a-b)/h⌋₊
  let f := fun u : ℝ=>u^(γ-1)*prattSeedSpreadG K θ u
  have hh : 0<h := div_pos (Real.log_pos (by norm_num)) hV
  have hLo : b+(n:ℝ)*h≤a := by
    have H := Nat.floor_le (div_nonneg (sub_nonneg.mpr hba) hh.le)
    have H' := (le_div_iff₀ hh).mp H
    linarith only [H']
  have hHi : a≤b+((n:ℝ)+1)*h := by
    have H := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((a-b)/h))
    linarith only [H]
  obtain ⟨hc,hm,hn⟩ := pratt_seed_spread_integrand_properties hθ hb ha hγ
  have H := pratt_seed_antitone_right_grid f a b h n hh hLo hHi hc hm hn
  exact (sub_le_iff_le_add).mpr H

#print axioms pratt_seed_spread_integral_mesh
end
end Pratt

