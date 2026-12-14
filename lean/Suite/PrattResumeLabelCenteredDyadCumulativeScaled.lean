import Suite.PrattResumeLabelCenteredDyadCumulative
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2100000

theorem pratt_label_scaled_half_cumulative (ℓ C : ℝ) (hℓ : 0<ℓ) (hℓ' : ℓ<1)
    (hC : 0≤C) :
    ∀ᶠ u : ℝ in atTop, let N := ⌊Real.exp u⌋₊
      let T := ⌈Real.exp (ℓ*u)⌉₊
      ∀ (f : ℕ→ℝ) (W : ℝ),0≤W →
        (∀ p≤N, f p≤C*u^2) →
        (∀ X : ℕ,T≤X→2*X≤N→(∑ p∈Finset.Icc (X+1) (2*X),f p)≤(X:ℝ)*W) →
        Real.exp (-u)*(∑ p∈Finset.Icc 1 N,f p)≤W+2 := by
  have hSmall := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1-ℓ) (by linarith)
  have hSmall₀ : Tendsto (fun u:ℝ=>(4*C)*(u^(2:ℝ)*Real.exp (-(1-ℓ)*u))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hSmall.const_mul (4*C)
  have hSmall' := hSmall₀.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
  have hGap := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 ℓ hℓ
  have hGap₀ : Tendsto (fun u:ℝ=>C*(u^(2:ℝ)*Real.exp (-ℓ*u))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hGap.const_mul C
  have hGap' := hGap₀.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hSmall',hGap',eventually_ge_atTop (1:ℝ)] with u hS hG hu
  dsimp only
  intro f W hW hF hDyad
  let N := ⌊Real.exp u⌋₊
  let y := Real.exp (ℓ*u)
  let T := ⌈y⌉₊
  have hy : 1≤y := Real.one_le_exp (by positivity)
  have hTup : (T:ℝ)<y+1 := Nat.ceil_lt_add_one (by positivity)
  have hNup : (N:ℝ)≤Real.exp u := Nat.floor_le (by positivity)
  have hY : (4*C)*u^2*Real.exp (-(1-ℓ)*u)≤1 := by
    change (4*C)*(u^(2:ℝ)*Real.exp (-(1-ℓ)*u))<1 at hS
    rw [Real.rpow_two] at hS
    linarith only [hS]
  have hSml : 4*y*(C*u^2)≤Real.exp u := by
    have H := mul_le_mul_of_nonneg_left hY (Real.exp_pos u).le
    calc
      _ = ((4*C)*u^2*Real.exp (-(1-ℓ)*u))*Real.exp u := by
        unfold y
        have he : Real.exp (-(1-ℓ)*u)*Real.exp u=Real.exp (ℓ*u) := by
          rw [←Real.exp_add,show -(1-ℓ)*u+u=ℓ*u by ring]
        calc
          _ = (4*C)*u^2*Real.exp (ℓ*u) := by ring
          _ = _ := by rw [←he]; ring
      _ ≤ _ := by nlinarith only [H]
  have hGapBound : C*u^2≤y := by
    change C*(u^(2:ℝ)*Real.exp (-ℓ*u))<1 at hG
    rw [Real.rpow_two,show -ℓ*u= -(ℓ*u) by ring,Real.exp_neg] at hG
    have hh := (mul_lt_mul_right (Real.exp_pos (ℓ*u))).mpr hG
    change C*u^2≤Real.exp (ℓ*u)
    have he : C*(u^2*(Real.exp (ℓ*u))⁻¹)*Real.exp (ℓ*u)=C*u^2 := by
      field_simp [(Real.exp_pos _).ne']
    rw [he,one_mul] at hh
    exact hh.le
  have hSml' (n : ℕ) (hn : n≤N) (hnT : n/2<T) :
      (∑ p∈Finset.Icc 1 n,f p)≤Real.exp u := by
    have hnU : (n:ℝ)≤4*y := by
      have hh : n≤2*T := by omega
      have hR : (n:ℝ)≤2*(T:ℝ) := by exact_mod_cast hh
      linarith
    calc
      _ ≤ ∑ _p∈Finset.Icc 1 n,C*u^2 := Finset.sum_le_sum
        (fun p hp=>hF p ((Finset.mem_Icc.mp hp).2.trans hn))
      _ = (n:ℝ)*(C*u^2) := by simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hnU (by positivity)).trans hSml
  have hGap' (n : ℕ) (hn : n≤N) (hnT : T≤n/2) (hnO : n≠2*(n/2)) :
      f n≤((n/2:ℕ):ℝ)*(1:ℝ) := by
    rw [mul_one]
    exact (hF n hn).trans (hGapBound.trans ((Nat.le_ceil y).trans (Nat.cast_le.mpr hnT)))
  have hAll := pratt_label_dyadic_half_cumulative f N T W 1 (Real.exp u) hW (by norm_num)
    (Real.exp_pos _).le hSml' hDyad hGap'
  calc
    _ ≤ Real.exp (-u)*((N:ℝ)*(W+1)+Real.exp u) :=
      mul_le_mul_of_nonneg_left hAll (Real.exp_pos _).le
    _ ≤ Real.exp (-u)*(Real.exp u*(W+1)+Real.exp u) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hNup (by linarith)) _)
        (Real.exp_pos _).le
    _ = _ := by
      have he : Real.exp (-u)*Real.exp u=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
      calc
        _ = (Real.exp (-u)*Real.exp u)*(W+2) := by ring
        _ = _ := by rw [he,one_mul]

#print axioms pratt_label_scaled_half_cumulative
end
end Pratt
