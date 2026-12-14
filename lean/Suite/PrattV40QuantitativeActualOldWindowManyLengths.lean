import Suite.PrattV40QuantitativeActualOldWindowTail
import Suite.PrattV40QuantitativeDeficiencyClockUnionAbsorption

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

/-- The original old-history exceptional events over all retained lengths.
Repeated numerical lengths may be represented once or many times. -/
theorem actual_old_window_deficiency_many_lengths (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ n : ℝ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
      (h : ℕ) (start : Pratt.PrattFKLState P) (L : Finset ℕ)
      (test : ℕ → List ℕ → Prop) (A : ℝ),
      n^5 ≤ h → 0 < A → A ≤ n^2 → 1 ≤ 25*θ*A →
      (L.card:ℝ) ≤ n →
      (∀ l ∈ L, 0 < l ∧ 4*l ≤ h ∧ 100*A^2 ≤ l ∧ (l:ℝ) ≤ n^2) →
      (∀ l ∈ L, ∀ b, (∑' t : SmoothHistory P hP l b,
        if test l (smoothHistoryWord hP l b t) then smoothHistoryWeight hP l b t else 0) ≤
          ENNReal.ofReal (Real.exp (-((l:ℝ)/A)))) →
      (∑' t : SmoothHistory P hP h start,
        if ∃ l ∈ L, θ*h ≤ (((Finset.range (h-l+1)).filter (fun a => test l
          (((smoothHistoryWord hP h start t).drop a).take l))).card:ℝ)
        then smoothHistoryWeight hP h start t else 0) ≤
          ENNReal.ofReal (Real.exp (-(θ/16)*h/A)) := by
  filter_upwards [source_deficiency_clock_union_absorbed (θ/8) (by positivity),
    eventually_ge_atTop (1:ℝ)] with n hn hn1
  intro P hP h start L test A hh hA hAN hAθ hCard hLen hLocal
  let T := SmoothHistory P hP h start
  let w := smoothHistoryWeight hP h start
  let E (l : ℕ) (t : T) := θ*h ≤
    (((Finset.range (h-l+1)).filter (fun a => test l
      (((smoothHistoryWord hP h start t).drop a).take l))).card:ℝ)
  have hh' : ∀ l ∈ L, (∑' t,if E l t then w t else 0) ≤
      ENNReal.ofReal (n^2*Real.exp (-(θ/8)*h/A)) := by
    intro l hl
    obtain ⟨hl0,hlh,hlA,hlN⟩ := hLen l hl
    exact (actual_old_window_deficient_clock_union hP l h start (test l) A θ
      hl0 hlh hA hθ hAθ hlA (hLocal l hl)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hlN (Real.exp_nonneg _)))
  have hu := countable_weighted_finite_union L w (fun t => ∃ l ∈ L,E l t) E (fun _ h => h)
  refine le_trans ?_ (hu.trans ((Finset.sum_le_sum hh').trans ?_))
  · apply ENNReal.tsum_le_tsum
    intro t
    have he : (∃ l ∈ L,E l t) ↔ ∃ l ∈ L,
      θ*h ≤ (((Finset.range (h-l+1)).filter (fun a => test l
        (((smoothHistoryWord hP h start t).drop a).take l))).card:ℝ) := Iff.rfl
    by_cases ht : ∃ l ∈ L,E l t
    · simp only [if_pos ht,if_pos (he.mp ht),w,le_refl]
    · simp only [if_neg ht,if_neg (fun h => ht (he.mpr h)),le_refl]
  · rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hm := mul_le_mul_of_nonneg_right hCard (show 0 ≤ n^2*Real.exp (-(θ/8)*h/A) by positivity)
    have H := hn h A hh hA hAN
    have e : -(θ/8)*(h:ℝ)/A = -(θ/8*(h:ℝ)/A) := by ring
    have e' : -(θ/16)*(h:ℝ)/A = -(θ/8/2*(h:ℝ)/A) := by ring
    calc
      _ ≤ _ := hm
      _ = n^3 * Real.exp (-(θ/8*(h:ℝ)/A)) := by rw [e]; ring
      _ ≤ _ := by rwa [e']

#print axioms actual_old_window_deficiency_many_lengths
end
end QuantitativePratt
