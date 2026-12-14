import Suite.PrattResumeHeightDyadicMain
import Suite.PrattResumeCarmichaelMainTheorem

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1650000

theorem pratt_nat_floor_log_ratio (x D : ℝ) (hx : 4≤x) (hD : 0<D) :
    let X := ⌊x⌋₊
    ((X:ℝ)/(Real.log (X:ℝ))^D)≤(2:ℝ)^D*(x/(Real.log x)^D) := by
  let X := ⌊x⌋₊
  have hx0 : 0≤x := by linarith
  have hf : (X:ℝ)≤x := Nat.floor_le hx0
  have hh : x<(X:ℝ)+1 := Nat.lt_floor_add_one x
  have hX : (2:ℝ)≤X := by linarith
  have lx : 0<Real.log x := Real.log_pos (by linarith)
  have lX : 0<Real.log (X:ℝ) := Real.log_pos (by linarith)
  have hxX : x≤(X:ℝ)^2 := by nlinarith only [hh,hX]
  have h := Real.log_le_log (by linarith : 0<x) hxX
  rw [Real.log_pow] at h
  push_cast at h
  have H := Real.rpow_le_rpow lx.le h hD.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) lX.le] at H
  have hd : 0<(Real.log (X:ℝ))^D := Real.rpow_pos_of_pos lX _
  have hDx : 0<(Real.log x)^D := Real.rpow_pos_of_pos lx _
  have hD2 : 0<(2:ℝ)^D := Real.rpow_pos_of_pos (by norm_num) _
  change (X:ℝ)/(Real.log (X:ℝ))^D≤_
  calc
    _ ≤ x/(Real.log (X:ℝ))^D := div_le_div_of_nonneg_right hf hd.le
    _ = ((2:ℝ)^D*x)/(((2:ℝ)^D)*(Real.log (X:ℝ))^D) := by field_simp <;> ring
    _ ≤ ((2:ℝ)^D*x)/(Real.log x)^D :=
      div_le_div_of_nonneg_left (by positivity) hDx H
    _ = _ := by ring

theorem pratt_real_ambient_height_and_carmichael (D : ℝ) (hD : 0<D) :
    (∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℝ in atTop,
      ((prattFullHeightExceptions ⌊x⌋₊ K).card:ℝ)≤
        (95*(2:ℝ)^D)*(x/(Real.log x)^D)) ∧
    (∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℝ in atTop,
      ((prattCarmichaelFullExceptions ⌊x⌋₊ K).card:ℝ)≤
        (204*(2:ℝ)^D)*(x/(Real.log x)^D)) := by
  constructor
  · obtain ⟨C,hC,H⟩:=pratt_manuscript_prime_height_final D hD
    refine ⟨4*(5*(C+1)+2),by linarith,?_⟩
    filter_upwards [tendsto_nat_floor_atTop.eventually H,eventually_ge_atTop (4:ℝ)] with x hx h4
    have hr := pratt_nat_floor_log_ratio x D h4 hD
    refine hx.2.trans ?_
    calc
      _ = 95*((⌊x⌋₊:ℝ)/(Real.log (⌊x⌋₊:ℝ))^D) := by ring
      _ ≤ 95*((2:ℝ)^D*(x/(Real.log x)^D)) :=
        mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = _ := by ring
  · obtain ⟨C,hC,H⟩:=pratt_manuscript_carmichael_final D hD
    refine ⟨C,hC,?_⟩
    filter_upwards [tendsto_nat_floor_atTop.eventually H,eventually_ge_atTop (4:ℝ)] with x hx h4
    have hr := pratt_nat_floor_log_ratio x D h4 hD
    refine hx.trans ?_
    calc
      _ = 204*((⌊x⌋₊:ℝ)/(Real.log (⌊x⌋₊:ℝ))^D) := by ring
      _ ≤ 204*((2:ℝ)^D*(x/(Real.log x)^D)) :=
        mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = _ := by ring

#print axioms pratt_real_ambient_height_and_carmichael
end
end Pratt
