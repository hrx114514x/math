import Suite.PrattResumeFKLDyad
import Mathlib.Data.Nat.Log

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000

/-- Bounded ratio mass of true chains from an explicit FKL finite count
    premise. The dyads are constructed from the actual real ratios. -/
theorem pratt_fkl_ratio_window_mass {X : Type*} (P : Finset X) (ratio : X→ℝ) (len : X→ℕ)
    (η C R : ℝ) (hη : 0<η) (hη' : η≤1) (hC : 0≤C) (hR : 1≤R)
    (hDouble : ∀ x∈P,(2:ℝ)^(len x)≤ratio x)
    (hWindow : ∀ x∈P,ratio x≤R)
    (hCount : ∀ r : ℝ,2≤r→((P.filter fun x=>ratio x≤r).card:ℝ)≤C*r^(1+η)) :
    ∑ x∈P,((2:ℝ)^η)^(len x)/ratio x ≤
      (C*(2:ℝ)^(1+η)/((2:ℝ)^(2*η)-1))*((2:ℝ)*R)^(2*η) := by
  classical
  let N := Nat.log 2 ⌊R⌋₊
  let d (x : X) := Nat.log 2 ⌊ratio x⌋₊
  let P₀ (i : ℕ) := P.filter (fun x=>d x=i)
  have hRat (x : X) (hx : x∈P) : 1≤ratio x :=
    (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans (hDouble x hx)
  have hMaps : ∀ x∈P,d x∈Finset.range (N+1) := fun x hx=>Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_mono (hWindow x hx))))
  have hLower (x : X) (hx : x∈P) : (2:ℝ)^(d x)≤ratio x := by
    have H : 1≤⌊ratio x⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hRat x hx)
    have H' : (2:ℝ)^(d x)≤(⌊ratio x⌋₊:ℕ) := by
      exact_mod_cast (Nat.pow_log_le_self 2 (show ⌊ratio x⌋₊≠0 by omega))
    exact H'.trans (Nat.floor_le (zero_le_one.trans (hRat x hx)))
  have hUpper (x : X) : ratio x<(2:ℝ)^(d x+1) := by
    have H := Nat.lt_pow_succ_log_self (b:=2) (by decide) ⌊ratio x⌋₊
    have H2 : (⌊ratio x⌋₊:ℝ)+1≤(2:ℝ)^(d x+1) := by
      exact_mod_cast (show ⌊ratio x⌋₊+1≤(2:ℕ)^(d x+1) from H)
    exact (Nat.lt_floor_add_one (ratio x)).trans_le H2
  have hCount' (i : ℕ) (hi : i < N+1) :
      ((P₀ i).card:ℝ)≤C*((2:ℝ)^(i+1))^(1+η) := by
    have H : 2≤(2:ℝ)^(i+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1 ≤ i+1 by omega)
    have HS : P₀ i⊆P.filter (fun x=>ratio x≤(2:ℝ)^(i+1)) := by
      intro x hx
      obtain ⟨hx',E⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx',E ▸ (hUpper x).le⟩
    exact (show ((P₀ i).card:ℝ)≤((P.filter fun x=>ratio x≤(2:ℝ)^(i+1)).card:ℝ)
      by exact_mod_cast (Finset.card_le_card HS)).trans (hCount _ H)
  have H := pratt_fkl_first_frontier_weight P₀ ratio len η C (N+1) hη hη' hC
    (fun i hi x hx=>hDouble x (Finset.mem_filter.mp hx).1)
    (fun i hi x hx=> (Finset.mem_filter.mp hx).2 ▸ hLower x (Finset.mem_filter.mp hx).1)
    hCount'
  have hNN : (2:ℝ)^(N+1)≤2*R := by
    have hf : 1≤⌊R⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hR)
    have HP : (2:ℝ)^N≤(⌊R⌋₊:ℕ) := by exact_mod_cast
      (Nat.pow_log_le_self 2 (show ⌊R⌋₊≠0 by omega))
    have HQ := HP.trans (Nat.floor_le (zero_le_one.trans hR))
    rw [pow_succ]
    convert mul_le_mul_of_nonneg_right HQ (by norm_num : (0:ℝ)≤2) using 1 <;> ring
  have hCoef : 0≤C*(2:ℝ)^(1+η)/((2:ℝ)^(2*η)-1) :=
    div_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by positivity)))
  rw [←Finset.sum_fiberwise_of_maps_to hMaps (fun x=>((2:ℝ)^η)^(len x)/ratio x)]
  exact H.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hNN (by positivity)) hCoef)

#print axioms pratt_fkl_ratio_window_mass
end
end Pratt
