import Suite.PrattResumeIteratesSeedSpreadMeshPositions
import Suite.PrattResumeIteratesSeedConeStep

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

theorem pratt_seed_cone_clock_large_child (N Lη b : ℝ)
    (hN : 1<N) (hη : 1≤Lη) (hb : 0<b) (hb1 : b≤1)
    (hτ : Real.log (1/b+Real.log 2)≤prattSeedConeClock Lη (2*N)) :
    Lη≤Real.log N ∧ Real.exp Lη≤N^b := by
  have hN0 := zero_lt_one.trans hN
  have hη0 := zero_lt_one.trans_le hη
  have hL : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hU : 0<1/b+Real.log 2 := by positivity
  have hLog : Real.log (2*N)=Real.log 2+Real.log N := Real.log_mul (by norm_num) hN0.ne'
  have hM := Real.exp_le_exp.mpr hτ
  unfold prattSeedConeClock at hM
  rw [Real.exp_log hU,Real.exp_log (div_pos (Real.log_pos (by linarith)) hη0)] at hM
  have H := (le_div_iff₀ hη0).mp hM
  rw [hLog,add_mul] at H
  have hAux := mul_le_mul_of_nonneg_left hη hL.le
  have hGain : (1/b)*Lη≤Real.log N := by nlinarith only [H,hAux]
  have hB : 1≤1/b := (le_div_iff₀ hb).mpr (by simpa only [one_mul] using hb1)
  refine ⟨(show Lη≤(1/b)*Lη by simpa only [one_mul] using mul_le_mul_of_nonneg_right hB hη0.le).trans hGain,?_⟩
  rw [Real.rpow_def_of_pos hN0]
  apply Real.exp_le_exp.mpr
  have hD := mul_le_mul_of_nonneg_right hGain hb.le
  have he : 1/b*Lη*b=Lη := by field_simp [hb.ne']
  rw [he] at hD
  nlinarith only [hD]

theorem pratt_seed_cone_placement_lower_actual (N Lη lo hi K j b a : ℝ)
    (hN : 1<N) (hη : 0<Lη) (hlo : 0<lo) (hhi : lo<hi)
    (hb : 0<b) (hba : b<a) (ha1 : a≤1) (hK : 0≤K)
    (hPlace : K+lo*Real.log a≤0)
    (hErr : Real.log 2/Real.log N≤1)
    (hClock : K+1≤lo*prattSeedConeClock Lη (2*N))
    (hWide : hi*(1-Real.log b)≤(hi-lo)*prattSeedConeClock Lη (2*N)/2)
    (hLow : lo*prattSeedConeClock Lη (2*N)≤j)
    (hHigh : j≤(lo+hi)*prattSeedConeClock Lη (2*N)/2) :
    1≤j-K ∧ ∀ u∈Icc b a, let τ := prattSeedConeClock Lη (N^u)
      lo*τ≤j-K ∧ j-K≤hi*τ := by
  refine ⟨by linarith only [hClock,hLow],?_⟩
  intro u hu
  dsimp only
  let e := Real.log (Real.log (2*N)/Real.log N)
  obtain ⟨hE0,hE1,hE2⟩ := pratt_seed_spread_clock_error Lη N hη hN
  have hu0 := hb.trans_le hu.1
  have hX : Real.log b≤Real.log u ∧ Real.log u≤Real.log a :=
    ⟨Real.log_le_log hb hu.1,Real.log_le_log hu0 hu.2⟩
  have hY := pratt_seed_lower_spread_cone lo hi (prattSeedConeClock Lη (2*N)) e
    (Real.log u) (Real.log a) (Real.log b) K j hlo hhi hE0 (hE1.trans hErr) hX hK hPlace
    hClock hWide hLow hHigh
  have hClockU := (pratt_seed_spread_exact_clock_and_cap Lη 0 0 N u hη le_rfl le_rfl hN hu0 (hu.2.trans ha1)).1
  have hC : prattSeedConeClock Lη (N^u)=prattSeedConeClock Lη (2*N)-e+Real.log u := by
    rw [hClockU,hE2]
    dsimp only [e]
    ring
  rw [hC]
  exact hY.2

theorem pratt_seed_cone_placement_upper_actual (N Lη lo hi K j b a : ℝ)
    (hN : 1<N) (hη : 0<Lη) (hlo : 0<lo) (hhi : lo<hi)
    (hb : 0<b) (hba : b<a) (ha1 : a≤1)
    (hPlace : hi*(Real.log 2/Real.log N)≤K+hi*Real.log b)
    (hClock : K+1≤lo*prattSeedConeClock Lη (2*N))
    (hWide : K≤(hi-lo)*prattSeedConeClock Lη (2*N)/2)
    (hLow : lo*prattSeedConeClock Lη (2*N)≤j)
    (hMid : (lo+hi)*prattSeedConeClock Lη (2*N)/2≤j)
    (hHigh : j≤hi*prattSeedConeClock Lη (2*N)) :
    1≤j-K ∧ ∀ u∈Icc b a, let τ := prattSeedConeClock Lη (N^u)
      lo*τ≤j-K ∧ j-K≤hi*τ := by
  refine ⟨by linarith only [hClock,hLow],?_⟩
  intro u hu
  dsimp only
  let e := Real.log (Real.log (2*N)/Real.log N)
  obtain ⟨hE0,hE1,hE2⟩ := pratt_seed_spread_clock_error Lη N hη hN
  have hu0 := hb.trans_le hu.1
  have hX : Real.log b≤Real.log u ∧ Real.log u≤0 :=
    ⟨Real.log_le_log hb hu.1,Real.log_nonpos hu0.le (hu.2.trans ha1)⟩
  have hPl := (mul_le_mul_of_nonneg_left hE1 (hlo.trans hhi).le).trans hPlace
  have hY := pratt_seed_upper_spread_cone lo hi (prattSeedConeClock Lη (2*N)) e
    (Real.log u) (Real.log b) K j hlo hhi hE0 hX hPl
    hClock hWide hLow hMid hHigh
  have hClockU := (pratt_seed_spread_exact_clock_and_cap Lη 0 0 N u hη le_rfl le_rfl hN hu0 (hu.2.trans ha1)).1
  have hC : prattSeedConeClock Lη (N^u)=prattSeedConeClock Lη (2*N)-e+Real.log u := by
    rw [hClockU,hE2]
    dsimp only [e]
    ring
  rw [hC]
  exact hY.2

#print axioms pratt_seed_cone_clock_large_child
#print axioms pratt_seed_cone_placement_lower_actual
#print axioms pratt_seed_cone_placement_upper_actual
end
end Pratt
