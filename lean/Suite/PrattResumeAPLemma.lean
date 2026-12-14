import Suite.PrattV14APAsymptotic
import Suite.PrattResumeAPScale

namespace Pratt
noncomputable section

/-- Lemma 1 (AP) of pratt.tex, with explicit constants and uniform exceptional
    set, now on the actual dyads of primes. The factor 2 in the exceptional
    count is independent of the count threshold B and coefficient A. -/
theorem pratt_manuscript_AP_lemma :
    ∃ B A : ℝ, 10 < B ∧ 0 < A ∧ ∀ (Q M : ℕ) (H : ℝ),
      Real.exp (10000 + Real.exp 2) ≤ (Q:ℝ) → 0 < M →
      let ℓ := Real.log (Q:ℝ)
      let U := Real.log ℓ
      let v := Real.log (M:ℝ)
      let w := 1 + Real.log (v/U)
      B*U ≤ v → v ≤ 2*ℓ → 1 ≤ H → H ≤ ℓ/4 →
      (((Finset.range Q).filter (fun j => (Q+1+j).Prime ∧
        A*(M:ℝ)*((1+H/v)/ℓ+1/(v*w^2)) <
          (dyadicPrimeSuccessorCount M (Q+1+j):ℝ))).card:ℝ)
         ≤ 2*(Q:ℝ)*Real.exp (-H) := by
  refine ⟨prattAPScaleConstant 0, prattAPThresholdConstant 0, ?_, ?_, ?_⟩
  · 
    have H : (12000:ℝ) ≤ max 12000 ((512*(prattPatternLossConstant 0+10))^2) :=
      le_max_left _ _
    have H' : (12000:ℝ) ≤ prattAPScaleConstant 0 := H.trans (le_max_right _ _)
    linarith
  · unfold prattAPThresholdConstant
    positivity
  · intro Q M H hQ hM
    dsimp only
    intro hLo hHi hH hH'
    obtain ⟨hQP,hU,hUL⟩ := pratt_ap_large_Q_log_conditions Q hQ
    exact pratt_AP_exceptional_explicit Q M 0 H hQP hM hU hUL hHi hLo hH hH'

#print axioms pratt_manuscript_AP_lemma
end
end Pratt
