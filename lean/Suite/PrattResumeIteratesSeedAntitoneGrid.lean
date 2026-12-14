import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

namespace Pratt
open Set MeasureTheory
open scoped BigOperators Interval
noncomputable section
set_option maxHeartbeats 5000000

/-- Fixed-spread grid comparison with the actual right endpoints.
The terminal non-full interval is charged along with the first-cell
Riemann error by a single h f(b). -/
theorem pratt_seed_antitone_right_grid (f : ℝ→ℝ) (a b h : ℝ) (n : ℕ)
    (hh : 0<h) (hLo : b+(n:ℝ)*h≤a) (hHi : a≤b+((n:ℝ)+1)*h)
    (hCont : ContinuousOn f (Icc b a))
    (hAnti : AntitoneOn f (Icc b a)) (hNon : ∀ x∈Icc b a, 0≤f x) :
    (∫ x in b..a,f x)≤h*(∑ i∈Finset.range n,f (b+((i:ℝ)+1)*h))+h*f b := by
  have hba : b≤a := (by nlinarith [mul_nonneg (show (0:ℝ) ≤ (n:ℝ) by positivity) hh.le] :
    b≤b+(n:ℝ)*h).trans hLo
  have hP (i : ℕ) (hi : i≤n) : b+(i:ℝ)*h∈Icc b a := by
    have H : (i:ℝ)≤n := by exact_mod_cast hi
    have H' := mul_le_mul_of_nonneg_right H hh.le
    exact ⟨by nlinarith [mul_nonneg (show (0:ℝ) ≤ (i:ℝ) by positivity) hh.le],by linarith only [H',hLo]⟩
  have hII (u v : ℝ) (hu : u∈Icc b a) (hv : v∈Icc b a) (huv : u≤v) :
      IntervalIntegrable f volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact hCont.mono (Icc_subset_Icc hu.1 hv.2)
  have hSeg (u v : ℝ) (hu : u∈Icc b a) (hv : v∈Icc b a) (huv : u≤v) :
      (∫ x in u..v,f x)≤(v-u)*f u := by
    have H := intervalIntegral.integral_mono_on (μ:=volume) huv (hII u v hu hv huv)
      (intervalIntegrable_const) (f:=f) (g:=fun _ : ℝ=>f u) (by
        intro x hx
        exact hAnti hu ⟨hu.1.trans hx.1,hx.2.trans hv.2⟩ hx.1)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using H
  have hBase (i : ℕ) (hi : i≤n) :
      (∫ x in b..(b+(i:ℝ)*h),f x)≤h*(∑ j∈Finset.range i,f (b+(j:ℝ)*h)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i≤n := by omega
      have h₁ := hP i hi'
      have h₂ := hP (i+1) hi
      have hInc : b+(i:ℝ)*h≤b+((i+1:ℕ):ℝ)*h := by push_cast; linarith
      rw [←intervalIntegral.integral_add_adjacent_intervals
        (hII b (b+(i:ℝ)*h) ⟨le_rfl,hba⟩ h₁ h₁.1)
        (hII (b+(i:ℝ)*h) (b+((i+1:ℕ):ℝ)*h) h₁ h₂ hInc)]
      have hS := hSeg _ _ h₁ h₂ hInc
      have hd : b+((i+1:ℕ):ℝ)*h-(b+(i:ℝ)*h)=h := by push_cast; ring
      rw [hd] at hS
      rw [Finset.sum_range_succ,mul_add]
      exact add_le_add (ih hi') hS
  have hT := hSeg (b+(n:ℝ)*h) a (hP n le_rfl) ⟨hba,le_rfl⟩ hLo
  have hT' : (∫ x in (b+(n:ℝ)*h)..a,f x)≤h*f (b+(n:ℝ)*h) := hT.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hHi]) (hNon _ (hP n le_rfl)))
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hII b (b+(n:ℝ)*h) ⟨le_rfl,hba⟩ (hP n le_rfl) (hP n le_rfl).1)
    (hII (b+(n:ℝ)*h) a (hP n le_rfl) ⟨hba,le_rfl⟩ hLo)]
  have B := add_le_add (hBase n le_rfl) hT'
  rw [←mul_add,←Finset.sum_range_succ,Finset.sum_range_succ'] at B
  push_cast at B
  rwa [mul_add,zero_mul,add_zero] at B

#print axioms pratt_seed_antitone_right_grid
end
end Pratt

