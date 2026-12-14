import Suite.PrattResumePressureGlobalTailFromActualRows

namespace Pratt
open scoped BigOperators
open Filter
noncomputable section

/-- Excluding finitely many small heights in the source's exponential
tail is harmless for the actual infinite prime-height moment. -/
theorem prattCriticalMoment_summable_of_eventual_tail (t δ σ C : ℝ)
    (hδ : 0<δ) (hσ : 1<σ)
    (HB : ∀ᶠ h : ℕ in atTop,
      prattCriticalTailMass σ h≤ C*Real.exp (-(t+δ)*h)) :
    Summable (prattCriticalMomentTerm t σ) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp HB
  let Z := ∑ j∈Finset.range N, Real.exp ((t+δ)*j)*prattCriticalTailMass σ j
  let C' := max C Z
  have H0 (j : ℕ) : 0≤prattCriticalTailMass σ j := by
    unfold prattCriticalTailMass
    exact tsum_nonneg (prattCriticalTailTerm_nonneg σ j)
  apply prattCriticalMoment_summable_of_tail t δ σ C' hδ
    (prattCriticalTailTerm_summable σ hσ)
  intro h
  by_cases H : N≤h
  · exact (hN h H).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have Hh : h∈Finset.range N := Finset.mem_range.mpr (lt_of_not_ge H)
  have B : Real.exp ((t+δ)*h)*prattCriticalTailMass σ h≤Z :=
    Finset.single_le_sum (f:=fun j : ℕ => Real.exp ((t+δ)*j)*prattCriticalTailMass σ j)
      (fun j _=>mul_nonneg (Real.exp_pos _).le (H0 j)) Hh
  have B' := mul_le_mul_of_nonneg_right
    (B.trans (le_max_right C Z)) (Real.exp_pos (-(t+δ)*h)).le
  have e : Real.exp ((t+δ)*h)*prattCriticalTailMass σ h*Real.exp (-(t+δ)*h)
      =prattCriticalTailMass σ h := by
    rw [show Real.exp ((t+δ)*h)*prattCriticalTailMass σ h * Real.exp (-(t+δ)*h) =
        prattCriticalTailMass σ h*(Real.exp ((t+δ)*h)*Real.exp (-(t+δ)*h)) by ring,
      ←Real.exp_add,show (t+δ)*(h:ℝ)+(-(t+δ))*(h:ℝ)=0 by ring,Real.exp_zero,mul_one]
  exact e ▸ B'

/-- The source's parameter margins assembled into convergence. The
remaining hypotheses are exactly quantitative bounds on genuine
free-start and crossing-suffix families plus their subexponential prefactor. -/
theorem pratt_critical_moment_from_actual_rows (a A ξ t δ s σ C : ℝ)
    (M : ℕ→ℝ) (hM : ∀ h,0≤M h) (hσ : 1<σ) (ha : 0<A) (hAA : a<A)
    (hξ : 0<ξ) (hs : 0≤s) (hδ : 0<δ) (hts : t+2*δ≤s)
    (htξ : t+2*δ≤(1-ξ)*s) (ht : ((t+2*δ:ℝ):EReal)<prattCriticalLambda A)
    (HG : ∀ᶠ h : ℕ in atTop, ∀ X : ℕ,
      prattCriticalHighStartMass X (prattCriticalSeedCutoff a h) h σ≤C*Real.exp (-(t+δ)*h))
    (HB : ∀ᶠ h : ℕ in atTop, ∀ X : ℕ, ∀ j∈Finset.range h,
      ∀ r∈prattCriticalEarlySeeds (prattCriticalSeedCutoff a h) j,
      prattCriticalSuffixMass X (prattCriticalSeedCutoff a h) (h-j) r σ≤
        (M h*Real.exp (-(s*((h:ℝ)-j))))*(1/(r:ℝ)))
    (HP : ∀ᶠ h : ℕ in atTop,
      ((Real.log (2:ℝ))^σ)⁻¹+(h:ℝ)*(M h*(1+(h:ℝ)^a)) ≤ C*Real.exp (δ*h)) :
    Summable (prattCriticalMomentTerm t σ) := by
  apply prattCriticalMoment_summable_of_eventual_tail t δ σ (2*C) hδ hσ
  filter_upwards [pratt_critical_global_tail_from_actual_rows a A ξ (t+2*δ) s σ M
    (fun h=>C*Real.exp (-(t+δ)*h)) hM hσ ha hAA hξ hs hts htξ ht HG HB, HP] with h HT hP
  refine HT.trans ?_
  have E := mul_le_mul_of_nonneg_right hP (Real.exp_pos (-(t+2*δ)*(h:ℝ))).le
  rw [mul_assoc,←Real.exp_add,show δ*(h:ℝ)+(-(t+2*δ))*(h:ℝ)=-(t+δ)*h by ring] at E
  simp only [neg_mul] at E ⊢
  linarith

#print axioms prattCriticalMoment_summable_of_eventual_tail
#print axioms pratt_critical_moment_from_actual_rows
end
end Pratt
