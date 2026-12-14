import Suite.PrattV40QuantitativeCanonicalPrefix
import Suite.PrattV40QuantitativeActualFullBlock

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

def literalLightBlock {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    (m n : ℕ) (b : Pratt.PrattFKLState P) :
    Finset (SmoothHistory P hP (m+4*n) b) :=
  ((sourceLightFinset hP h2 (4*n) b n ((n:ℝ)^2) ((1/10000)*n)).sigma
    (fun u => sourceLightFinset hP h2 m (smoothHistoryEndpoint hP (4*n) b u) n
      ((Real.log n)^2) ((1/10000)*Real.log n))).image (splitSmoothHistory hP m (4*n) b).symm

/-- The actual all-start probability bound for the complete literal
light event, at the original prefix length and any continuation clock.
Analytic inputs are isolated to counts of exceptional target vectors
and the fixed-pivot estimate outside them. -/
theorem actual_literal_uniform_block :
    ∀ᶠ n : ℕ in atTop, ∀ P (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
      (b : Pratt.PrattFKLState P) (m : ℕ)
      (T : Finset ℕ) (hT : T ⊆ P)
      (hh : ∀ p ∈ T, n < p ∧ p ≤ 2*n)
      (L : Finset ℕ) (hLP : L ⊆ P) (hL : ∀ p ∈ L, (p:ℝ) ≤ Real.sqrt n)
      (bad : Pratt.PrattFKLState L → Finset (ℕ → ℕ)),
      (∀ e, ((bad e).card:ℝ) ≤ (∏ p ∈ T,p:ℕ) * Real.exp (-(n:ℝ)/20)) →
      (∀ a : Pratt.PrattFKLState P,
        actualTargetVector T hT a ∉ bad (restrictFKLState hLP a) →
        (∑ u ∈ sourceLightFinset hP h2 m a n ((Real.log n)^2) ((1/10000)*Real.log n),
          smoothHistoryWeight hP m a u) ≤ ENNReal.ofReal (1-1/65536)) →
      (∑ t ∈ literalLightBlock hP h2 m n b, smoothHistoryWeight hP (m+4*n) b t)
        ≤ ENNReal.ofReal (1-1/131072) := by
  filter_upwards [actual_literal_prefix_with_low_states] with n hp
  intro P hP h2 b m T hT hh L hLP hL bad hBad hGood
  let W := sourceLightFinset hP h2 (4*n) b n ((n:ℝ)^2) ((1/10000)*n)
  let ep := smoothHistoryEndpoint hP (4*n) b
  let F := fun x => sourceLightFinset hP h2 m (ep x) n ((Real.log n)^2) ((1/10000)*Real.log n)
  let isBad := fun x => actualTargetVector T hT (ep x) ∈ bad (restrictFKLState hLP (ep x))
  apply actual_pivot_full_block_uniform_gap hP m (4*n) b W F _ isBad
  · intro t ht
    unfold literalLightBlock at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    rw [(splitSmoothHistory hP m (4*n) b).apply_symm_apply]
    exact Finset.mem_sigma.mp hu
  · have h := hp P hP h2 b T hT hh L hLP hL bad hBad
    dsimp only at h
    convert h using 2
    ext t
    simp only [Finset.mem_filter]
    rfl
  · intro x _ hx
    exact hGood (ep x) hx

#print axioms actual_literal_uniform_block
end
end QuantitativePratt
