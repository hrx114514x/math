import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Pratt
open scoped BigOperators Topology
open Filter
set_option maxHeartbeats 2500000
noncomputable section

/-- The uniform fixed-exponent FKL row contraction needs no prime
number theorem: the entire integer p-series tail is a majorant. -/
theorem fkl_fixed_exponent_tail_product (s : ℝ) (hs : 1<s) :
    ∃ Y : ℕ,2≤Y ∧ ∀ A : Finset ℕ,(∀ p∈A,Y≤p) →
      (∏ p∈A,(1-1/(p:ℝ)^s)⁻¹)<(2:ℝ)^s-1 := by
  let g (n : ℕ) : ℝ := 1/(n:ℝ)^s
  have hg0 (n : ℕ) : 0≤g n := by unfold g; positivity
  have hg : Summable g := Real.summable_one_div_nat_rpow.mpr hs
  have hBase : (2:ℝ)<(2:ℝ)^s := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hs
  let c := Real.log ((2:ℝ)^s-1)/2
  have hc : 0<c := div_pos (Real.log_pos (by linarith only [hBase])) (by norm_num)
  have hTail : Tendsto (fun j : ℕ=>∑' k, g (k+j)) atTop (𝓝 0) :=
    tendsto_sum_nat_add g
  have hev : ∀ᶠ j : ℕ in atTop, (∑' k,g (k+j))<c :=
    (tendsto_order.mp hTail).2 c hc
  obtain ⟨y,hy⟩ := eventually_atTop.mp hev
  let Y := max 2 y
  have hY := hy Y (le_max_right _ _)
  refine ⟨Y,le_max_left _ _,?_⟩
  intro A hA
  have hSy : Summable (fun k=>g (k+Y)) := (summable_nat_add_iff Y).mpr hg
  have hBound : (∑ p∈A,g p)≤∑' k,g (k+Y) := by
    let B := A.image (fun p=>p-Y)
    have H : (∑ k∈B,g (k+Y))≤∑' k,g (k+Y) :=
      Summable.sum_le_tsum B (fun k _=>hg0 (k+Y)) hSy
    have hEq : (∑ k∈B,g (k+Y))=∑ p∈A,g p := by
      unfold B
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro p hp
        rw [Nat.sub_add_cancel (hA p hp)]
      · intro a ha b hb H
        have H1 := Nat.sub_add_cancel (hA a ha)
        have H2 := Nat.sub_add_cancel (hA b hb)
        omega
    rw [hEq] at H
    exact H
  have hCoin (p : ℕ) (hp : p∈A) : g p≤1/2 := by
    have HP : (2:ℝ)≤p := by exact_mod_cast (show 2≤p from (le_max_left _ _).trans (hA p hp))
    have hP0 : (0:ℝ)<p := by linarith only [HP]
    have H : (p:ℝ)≤(p:ℝ)^s := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith only [HP] : (1:ℝ)≤p) hs.le
    exact div_le_div_of_nonneg_left one_pos.le (by norm_num) (HP.trans H)
  have hPos (p : ℕ) (hp : p∈A) : 0<1-g p := by linarith only [hCoin p hp]
  have hlog (p : ℕ) (hp : p∈A) : Real.log ((1-g p)⁻¹)≤2*g p := by
    have H := Real.log_le_sub_one_of_pos (inv_pos.mpr (hPos p hp))
    have H' : (1-g p)⁻¹-1≤2*g p := by
      rw [sub_le_iff_le_add,← one_div]
      apply (div_le_iff₀ (hPos p hp)).mpr
      have h := mul_le_mul_of_nonneg_right (hCoin p hp) (hg0 p)
      nlinarith only [h]
    exact H.trans H'
  have hlogSum : (∑ p∈A,Real.log ((1-g p)⁻¹))<Real.log ((2:ℝ)^s-1) := by
    have H := Finset.sum_le_sum (s:=A) hlog
    rw [← Finset.mul_sum] at H
    unfold c at hY
    linarith only [H,hBound,hY]
  have hLogProd : Real.log (∏ p∈A,(1-g p)⁻¹)=∑ p∈A,Real.log ((1-g p)⁻¹) :=
    Real.log_prod A _ fun p hp=>(inv_pos.mpr (hPos p hp)).ne'
  have hPPos : 0<∏ p∈A,(1-g p)⁻¹ :=
    Finset.prod_pos fun p hp=>inv_pos.mpr (hPos p hp)
  apply (Real.log_lt_log_iff hPPos (by linarith only [hBase])).mp
  rw [hLogProd]
  exact hlogSum

/-- Fixed-s contraction also follows from the additive mass of
the rough factor. This version directly fits a finite CRT expansion. -/
theorem fkl_fixed_exponent_rough_factor (s : ℝ) (hs : 1<s) :
    ∃ Y : ℕ,2≤Y ∧ ∀ A : Finset ℕ,(∀ p∈A,Y≤p) →
      1+(∑ p∈A,1/(p:ℝ)^s)<(2:ℝ)^s-1 := by
  let g (n : ℕ) : ℝ := 1/(n:ℝ)^s
  have hg0 (n : ℕ) : 0≤g n := by unfold g; positivity
  have hg : Summable g := Real.summable_one_div_nat_rpow.mpr hs
  have hBase : (2:ℝ)<(2:ℝ)^s := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hs
  let c := (2:ℝ)^s-2
  have hc : 0<c := sub_pos.mpr hBase
  have hTail : Tendsto (fun j : ℕ=>∑' k, g (k+j)) atTop (𝓝 0) := tendsto_sum_nat_add g
  have hev : ∀ᶠ j : ℕ in atTop, (∑' k,g (k+j))<c := (tendsto_order.mp hTail).2 c hc
  obtain ⟨y,hy⟩ := eventually_atTop.mp hev
  let Y := max 2 y
  refine ⟨Y,le_max_left _ _,?_⟩
  intro A hA
  have hY := hy Y (le_max_right _ _)
  have hSy : Summable (fun k=>g (k+Y)) := (summable_nat_add_iff Y).mpr hg
  let B := A.image (fun p=>p-Y)
  have H : (∑ k∈B,g (k+Y))≤∑' k,g (k+Y) :=
    Summable.sum_le_tsum B (fun k _=>hg0 (k+Y)) hSy
  have hEq : (∑ k∈B,g (k+Y))=∑ p∈A,g p := by
    unfold B
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.sub_add_cancel (hA p hp)]
    · intro a ha b hb H
      have H1 := Nat.sub_add_cancel (hA a ha)
      have H2 := Nat.sub_add_cancel (hA b hb)
      omega
  rw [hEq] at H
  change 1+(∑ p∈A,g p)<_
  unfold c at hY
  linarith only [H,hY]

#print axioms fkl_fixed_exponent_tail_product
#print axioms fkl_fixed_exponent_rough_factor
end
end Pratt
