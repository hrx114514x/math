import Suite.PrattResumeIteratesSeedWeightedGrid

namespace Pratt
open Set MeasureTheory Classical
open scoped BigOperators Interval
noncomputable section
set_option maxHeartbeats 6500000

/-- The original gain >10, actual integer-rounded full dyads and
the actual right Riemann mesh give a seed pool with weighted kernel
mass at least 7ρ. The rounding of the first endpoint costs at most
one more mesh cell. -/
theorem pratt_seed_actual_weighted_gain_seven
    (A : Finset ℕ) (K N : ℕ) (θ γ b₀ a ρ : ℝ)
    (hN : 2≤N) (hθ : 0<θ) (hγ : γ≤1) (hb₀ : 0<b₀) (hba : b₀<a) (ha : a≤θ^K) (hρ : 0≤ρ)
    (hGain : 10< ∫ u : ℝ in b₀..a,u^(γ-1)*prattSeedSpreadG K θ u)
    (hSmall :
      let V := Real.log (N:ℝ)
      let h := Real.log 2/V
      h≤a-b₀ ∧ h*(b₀^(γ-1)*prattSeedSpreadG K θ b₀)≤1)
    (hDensity :
      let V := Real.log (N:ℝ)
      let B := ⌈(N:ℝ)^b₀⌉₊
      let b := Real.log (B:ℝ)/V
      let h := Real.log 2/V
      let n := ⌊(a-b)/h⌋₊
      ∀ i∈Finset.range n,
      let t := B*2^(i+1)
      let u := Real.log (t:ℝ)/V
      ρ*u^γ*(t:ℝ)/Real.log (t:ℝ) ≤
      ((((A.filter (fun q=>B*2^i<q ∧ q≤t)).card)):ℝ)) :
    let B := ⌈(N:ℝ)^b₀⌉₊
    let V := Real.log (N:ℝ)
    7*ρ ≤ ∑ q∈A.filter (fun q=>B<q ∧ Real.log (q:ℝ)/V≤a),
      prattSeedSpreadG K θ (Real.log (q:ℝ)/V)/(q:ℝ) := by
  dsimp only
  let V := Real.log (N:ℝ)
  let B := ⌈(N:ℝ)^b₀⌉₊
  let b := Real.log (B:ℝ)/V
  let h := Real.log 2/V
  let n := ⌊(a-b)/h⌋₊
  let g := fun u : ℝ=>u^(γ-1)*prattSeedSpreadG K θ u
  have hN' : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN0 : (0:ℝ)<N := zero_lt_one.trans hN'
  have hV : 0<V := Real.log_pos hN'
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hh : 0<h := div_pos hl hV
  have hPow : (1:ℝ)<(N:ℝ)^b₀ := by
    rw [Real.rpow_def_of_pos hN0]
    exact Real.one_lt_exp_iff.mpr (mul_pos hV hb₀)
  have hC : (N:ℝ)^b₀≤(B:ℝ) := Nat.le_ceil _
  have hB' : (1:ℝ)<B := hPow.trans_le hC
  have hB2 : 2≤B := Nat.succ_le_of_lt (by exact_mod_cast hB')
  have hC2 : (B:ℝ)≤2*(N:ℝ)^b₀ := by
    have H := Nat.ceil_lt_add_one (Real.rpow_nonneg hN0.le b₀)
    linarith only [H,hPow]
  have hLogL := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hC
  have hLogR := Real.log_le_log (zero_lt_one.trans hB') hC2
  rw [Real.log_rpow hN0] at hLogL
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN0 _).ne',Real.log_rpow hN0] at hLogR
  have hBL : b₀≤b := (le_div_iff₀ hV).mpr (by simpa only [mul_comm] using hLogL)
  have hBR : b≤b₀+h := by
    dsimp [b,h]
    apply (div_le_iff₀ hV).mpr
    rw [add_mul,div_mul_cancel₀ _ hV.ne']
    nlinarith only [hLogR]
  have hb : 0<b := hb₀.trans_le hBL
  have hba' : b≤a := hBR.trans (by linarith only [hSmall.1])
  have hMesh : b+(n:ℝ)*h≤a := by
    have H := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hba') hh.le))
    linarith only [H]
  have hM := pratt_seed_weighted_dyads_to_kernel_mass A K N B n θ γ a ρ hN hB2 hθ hγ ha hρ hMesh hDensity
  have hInt := pratt_seed_spread_integral_mesh K θ γ b a V hθ hγ hb hba' ha hV
  have ⟨hc,hm,hn⟩ := pratt_seed_spread_integrand_properties hθ hb₀ ha hγ
  have hgn : 0≤g b₀ := hn _ ⟨le_rfl,hba.le⟩
  have hMono : g b≤g b₀ := hm ⟨le_rfl,hba.le⟩ ⟨hBL,hba'⟩ hBL
  have hH := mul_le_mul_of_nonneg_left hMono hh.le
  have Hcut : (∫ u in b₀..b,g u)≤(b-b₀)*g b₀ := by
    have H := intervalIntegral.integral_mono_on (μ:=volume) hBL
      ((hc.mono (by rw [uIcc_of_le hBL]; exact Icc_subset_Icc le_rfl hba')).intervalIntegrable)
      intervalIntegrable_const (f:=g) (g:=fun _ : ℝ=>g b₀) (fun x hx=>
        hm ⟨le_rfl,hba.le⟩ ⟨hx.1,hx.2.trans hba'⟩ hx.1)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using H
  have Hc1 := Hcut.trans (mul_le_mul_of_nonneg_right (by linarith only [hBR] : b-b₀≤h) hgn)
  have hFull : (∫ u in b₀..a,g u)=(∫ u in b₀..b,g u)+(∫ u in b..a,g u) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (by rw [uIcc_of_le hBL]; exact Icc_subset_Icc le_rfl hba')).intervalIntegrable)
      ((hc.mono (by rw [uIcc_of_le hba']; exact Icc_subset_Icc hBL le_rfl)).intervalIntegrable)
  change 10<(∫ u in b₀..a,g u) at hGain
  rw [hFull] at hGain
  have hGain' : 8≤h*(∑ i∈Finset.range n,g (b+((i:ℝ)+1)*h)) := by
    change (∫ u in b..a,g u)-h*g b ≤ h*(∑ i∈Finset.range n,g (b+((i:ℝ)+1)*h)) at hInt
    have hS : h*g b₀≤1 := hSmall.2
    linarith only [hInt,hGain,Hc1,hH,hS]
  have hL : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hW : 7*ρ≤ρ/Real.log 2*8 := by
    have H := mul_le_mul_of_nonneg_left hL (show 0≤7*ρ by positivity)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hl).mpr
    nlinarith only [H,hρ]
  apply (hW.trans (mul_le_mul_of_nonneg_left hGain' (by positivity : 0≤ρ/Real.log 2))).trans
  have hEq : ρ/Real.log 2*(h*(∑ i∈Finset.range n,g (b+((i:ℝ)+1)*h)))=
      ρ/V*(∑ i∈Finset.range n,g (b+((i:ℝ)+1)*h)) := by dsimp [h]; field_simp [hl.ne',hV.ne']; ring
  rw [hEq]
  exact hM

#print axioms pratt_seed_actual_weighted_gain_seven
end
end Pratt
