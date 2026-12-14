import Suite.PrattV40QuantitativeHistoryTrace

namespace QuantitativePratt
open Classical
open scoped ENNReal BigOperators
noncomputable section

theorem source_smooth_two_choice_subsingleton {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (h2 : 2 ∈ P) (b : Pratt.PrattFKLState P) (u v : SmoothChoice P hP b)
    (hu : smoothChoiceMultiplier u=2) (hv : smoothChoiceMultiplier v=2) : u=v := by
  have hD : Pratt.prattFKLRowSupport b = {⟨2,h2⟩} := by
    ext p
    rw [Finset.mem_singleton]
    change smoothChoiceMultiplier u = 2 at hu
    change actualSmoothMultiplier b u.1 = 2 at hu
    rw [actual_smooth_multiplier_support hP b u.1 p,hu]
    constructor
    · intro hp
      exact Subtype.ext (Nat.dvd_prime Nat.prime_two |>.mp hp |>.resolve_left
        (Nat.Prime.ne_one (hP p.val p.property)))
    · intro hp
      simp [hp]
  have hF := actual_smooth_predecessor_card P hP b _ (actual_smooth_multiplier_support hP b u.1)
  rw [← show smoothChoiceMultiplier u=actualSmoothMultiplier b u.1 from rfl,hu,hD] at hF
  have hCard : (Pratt.prattFKLRowFiber P hP b 2).card = 1 := by simpa using hF
  let v₁ : Pratt.prattFKLRowFiber P hP b 2 :=
    ⟨smoothChoiceNext u, by simpa only [← hu] using u.2.property⟩
  let v₂ : Pratt.prattFKLRowFiber P hP b 2 :=
    ⟨smoothChoiceNext v, by simpa only [← hv] using v.2.property⟩
  have hc : Fintype.card (Pratt.prattFKLRowFiber P hP b 2)=1 := by simpa using hCard
  have hs : Subsingleton (Pratt.prattFKLRowFiber P hP b 2) :=
    Fintype.card_le_one_iff_subsingleton.mp hc.le
  exact actual_smoothChoice_multiplier_next_injective (Prod.ext (hu.trans hv.symm)
    (congrArg Subtype.val (hs.elim v₁ v₂)))

theorem source_smooth_reciprocal_row_moment {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (h2 : 2 ∈ P) (b : Pratt.PrattFKLState P) :
    (∑' u : SmoothChoice P hP b,smoothChoiceWeight u*smoothChoiceWeight u) ≤ ENNReal.ofReal (3/8:ℝ) := by
  let f (u : SmoothChoice P hP b) : ℝ≥0∞ := if smoothChoiceMultiplier u=2 then smoothChoiceWeight u else 0
  have hf : (∑' u,f u)≤ENNReal.ofReal (1/2:ℝ) := by
    by_cases H : ∃ u : SmoothChoice P hP b,smoothChoiceMultiplier u=2
    · rcases H with ⟨u,hu⟩
      rw [tsum_eq_single u]
      · simp [f,hu,smoothChoiceWeight]
      · intro v hv
        exact if_neg (fun he=>hv (source_smooth_two_choice_subsingleton hP h2 b v u he hu))
    · simp [f,not_exists.mp H]
  have H (u : SmoothChoice P hP b) : smoothChoiceWeight u*smoothChoiceWeight u ≤
      ENNReal.ofReal (1/4:ℝ)*smoothChoiceWeight u+ENNReal.ofReal (1/4:ℝ)*f u := by
    by_cases hu : smoothChoiceMultiplier u=2
    · have hh : smoothChoiceWeight u=ENNReal.ofReal (1/2:ℝ) := by norm_num [smoothChoiceWeight,hu]
      simp only [f,if_pos hu,hh]
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2),
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/4),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · have hf : f u=0 := if_neg hu
      rw [hf,mul_zero,add_zero,mul_comm (ENNReal.ofReal (1/4:ℝ))]
      apply mul_le_mul_left'
      have hm : 2 ∣ smoothChoiceMultiplier u := (actual_smooth_multiplier_support hP b u.1 ⟨2,h2⟩).mp
        (Pratt.pratt_fkl_two_in_support P hP h2 b)
      have hb := smoothChoice_multiplier_ge_two h2 u
      have h4 : 4 ≤ smoothChoiceMultiplier u := by omega
      have h : (1:ℝ)/(smoothChoiceMultiplier u:ℝ) ≤ 1/4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h4)
      change ENNReal.ofReal _ ≤ _
      exact ENNReal.ofReal_le_ofReal h
  refine (ENNReal.tsum_le_tsum H).trans ?_
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,smoothChoiceLaw_total]
  calc
    _ ≤ ENNReal.ofReal (1/4:ℝ)*1+ENNReal.ofReal (1/4:ℝ)*ENNReal.ofReal (1/2:ℝ) := add_le_add_left (mul_le_mul_left' hf _) _
    _ = ENNReal.ofReal (3/8:ℝ) := by
      rw [mul_one,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/4),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

#print axioms source_smooth_reciprocal_row_moment

end
end QuantitativePratt
