import Suite.PPTV23UniformPathCoefficients

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def forwardPart (B : I→I→ℝ) (site : I→ℕ) (i j : I) : ℝ :=
  if site i+1=site j then B i j else 0

theorem forwardPart_no_large (B : I→I→ℝ) (site : I→ℕ) (i j : I)
    (h : site i+1<site j) : forwardPart B site i j=0 := by
  simp [forwardPart,ne_of_lt h]

theorem pathCoefficient_exact_leading_forward (B₀ B₁ : I→I→ℝ) (site : I→ℕ)
    (h₀ : ∀ i j,site i≠site j → B₀ i j=0)
    (h₁ : ∀ i j,site i+1<site j → B₁ i j=0)
    (p k : ℕ) (i j : I) (dist : site i+k=site j) :
    pathCoefficient B₀ B₁ p k i j=pathCoefficient B₀ (forwardPart B₁ site) p k i j := by
  induction p generalizing k j with
  | zero => rfl
  | succ p ih =>
    have ordinary (k : ℕ) (dist : site i+k=site j) :
        (∑ u,B₀ u j*pathCoefficient B₀ B₁ p k i u)=
        ∑ u,B₀ u j*pathCoefficient B₀ (forwardPart B₁ site) p k i u := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases e : site u=site j
      · rw [ih k u (dist.trans e.symm)]
      · simp [h₀ u j e]
    cases k with
    | zero => exact ordinary 0 dist
    | succ k =>
      simp only [pathCoefficient]
      rw [ordinary (k+1) dist]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      by_cases e : site u+1=site j
      · have z : site i+k=site u := by omega
        simp [forwardPart,e,ih k u z]
      · have ee : forwardPart B₁ site u j=0 := by simp [forwardPart,e]
        rw [ee,zero_mul]
        by_cases h : site u+1<site j
        · rw [h₁ u j h,zero_mul]
        · have z : site i+k<site u := by omega
          rw [pathCoefficient_large_distance_zero B₀ B₁ site (fun i j h => h₀ i j (ne_of_lt h)) h₁ p k i u z,mul_zero]

#print axioms pathCoefficient_exact_leading_forward
end
end LeanSuite.PPTSlot
