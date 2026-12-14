import Suite.PrattResumeIteratesSeedRowGoodModulus
namespace Pratt
open Set MeasureTheory
open scoped Interval
noncomputable section
set_option maxHeartbeats 6000000

theorem pratt_seed_cell_integral_error (f : ℝ→ℝ) (a B L Z F : ℝ)
    (haB : a≤B) (haL : a≤L) (hBZ : B≤Z) (hLZ : L≤Z)
    (hL : L-a≤1) (hB : Z-B≤1)
    (hF : 0≤F) (hf : ContinuousOn f (Icc a Z))
    (h : ∀ t∈Icc a Z,0≤f t ∧ f t≤F) :
    |(∫ t in a..B,f t)-(∫ t in L..Z,f t)|≤2*F := by
  have hi (x y : ℝ) (hax : a≤x) (hxy : x≤y) (hyZ : y≤Z) :
      IntervalIntegrable f volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    exact hf.mono (fun t ht=>⟨hax.trans ht.1,ht.2.trans hyZ⟩)
  have hI (x y : ℝ) (hax : a≤x) (hxy : x≤y) (hyZ : y≤Z) (hD : y-x≤1) :
      0≤(∫ t in x..y,f t) ∧ (∫ t in x..y,f t)≤F := by
    constructor
    · exact intervalIntegral.integral_nonneg hxy (fun t ht=>(h t ⟨hax.trans ht.1,ht.2.trans hyZ⟩).1)
    · have H := intervalIntegral.integral_mono_on hxy (hi x y hax hxy hyZ)
        (continuous_const.intervalIntegrable x y) (fun t ht=>(h t ⟨hax.trans ht.1,ht.2.trans hyZ⟩).2)
      rw [intervalIntegral.integral_const,smul_eq_mul] at H
      exact H.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hF)
  have H₁ := intervalIntegral.integral_add_adjacent_intervals (hi a B le_rfl haB hBZ)
    (hi B Z haB hBZ le_rfl)
  have H₂ := intervalIntegral.integral_add_adjacent_intervals (hi a L le_rfl haL hLZ)
    (hi L Z haL hLZ le_rfl)
  have HX := hI a L le_rfl haL hLZ hL
  have HY := hI B Z haB hBZ le_rfl hB
  have hEq : (∫ t in a..B,f t)-(∫ t in L..Z,f t)=
      (∫ t in a..L,f t)-(∫ t in B..Z,f t) := by linarith only [H₁,H₂]
  rw [hEq]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg HX.1,abs_of_nonneg HY.1]; linarith only [HX.2,HY.2])

#print axioms pratt_seed_cell_integral_error
end
end Pratt
