import Suite.FKSGroupGain223Refined
import Suite.FKSGroupGainSixOrdinaryMargin

namespace FKS
noncomputable section

/-- Six vertices on two three-edge sides. Outside the two special
rank lists, 1/400 exceeds the worst 223 deficit by more than
4/20000. In the special case one strict/tied saving suffices; if
both are wholly rejected, the excluded six-leaf flags leave only
the both-222 zero-margin possibility. -/
theorem gain_six_three_margin_from_live_deficits
    (D₁ D₂ saving : ℝ) (two₁ two₂ six₁ six₂ : Prop)
    (hD₁ : -(289:ℝ)/127008  ≤  D₁) (hD₂ : -(289:ℝ)/127008  ≤  D₂)
    (hSav : 0 ≤ saving)
    (hType₁ : D₁<1/400 → two₁ ∨ six₁)
    (hType₂ : D₂<1/400 → two₂ ∨ six₂)
    (hZero₁ : two₁ → D₁=0) (hZero₂ : two₂ → D₂=0)
    (hWeak : (D₁<1/400∧D₂<1/400) → 
        (1/12 ≤ saving) ∨ (¬(six₁∧six₂) ∧ ¬(six₁∧two₂) ∧ ¬(two₁∧six₂))) :
    (4:ℝ)/20000 ≤ D₁+D₂+saving ∨ (two₁∧two₂∧0 ≤ D₁+D₂+saving) := by
  by_cases H₁ : 1/400 ≤ D₁
  · exact Or.inl (by norm_num at H₁ hD₂ ⊢; linarith only [H₁,hD₂,hSav])
  by_cases H₂ : 1/400 ≤ D₂
  · exact Or.inl (by norm_num at H₂ hD₁ ⊢; linarith only [H₂,hD₁,hSav])
  have HE₁ := lt_of_not_ge H₁
  have HE₂ := lt_of_not_ge H₂
  rcases hWeak ⟨HE₁,HE₂⟩ with H|⟨Ha,Hb,Hc⟩
  · exact Or.inl (by norm_num at H hD₁ hD₂ ⊢; linarith only [H,hD₁,hD₂])
  rcases hType₁ HE₁ with H|H <;> rcases hType₂ HE₂ with G|G
  · exact Or.inr ⟨H,G,by rw [hZero₁ H,hZero₂ G,zero_add,zero_add]; exact hSav⟩
  · exact (Hc ⟨H,G⟩).elim
  · exact (Hb ⟨H,G⟩).elim
  · exact (Ha ⟨H,G⟩).elim

/-- The exact tied fee discount is already ample at rank 2 or 3
to pay both worst 223 deficits. -/
theorem gain_special_tied_saving (i : ℕ) (h₂ : 2 ≤ i) (h₃ : i ≤ 3) :
    (1/12:ℝ) ≤ componentBase i/((i:ℝ)+1) := by
  interval_cases i <;> norm_num [componentBase,starSurcharge]

#print axioms gain_six_three_margin_from_live_deficits
end
end FKS
