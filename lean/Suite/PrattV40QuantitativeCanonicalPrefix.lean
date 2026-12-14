import Suite.PrattV40QuantitativeLiteralBadBudget
import Suite.PrattV40QuantitativePrimeProduct
import Suite.PrattV40QuantitativeVirtualHistory

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceLightFinset {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    (k : ℕ) (b : Pratt.PrattFKLState P) (n A B : ℝ) :
    Finset (SmoothHistory P hP k b) :=
  (literal_light_event_finite hP h2 k b n A B).toFinset

theorem mem_sourceLightFinset {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    (k : ℕ) (b : Pratt.PrattFKLState P) (n A B : ℝ) (x : SmoothHistory P hP k b) :
    x ∈ sourceLightFinset hP h2 k b n A B ↔ SourceLightBudget hP k b n A B x := by
  simp [sourceLightFinset]

/-- Zero-extended canonical target vector from the actual endpoint. -/
def actualTargetVector {P : Finset ℕ} (T : Finset ℕ) (hT : T ⊆ P)
    (b : Pratt.PrattFKLState P) (p : ℕ) : ℕ :=
  if h : p ∈ T then normalizedFKLState b ⟨p,hT h⟩ else 0

/-- At the literal prefix length 4n, the only bad-prefix input is the
number of bad residue vectors as a function of the actual low state. -/
theorem actual_literal_prefix_with_low_states :
    ∀ᶠ n : ℕ in atTop, ∀ P (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
      (b : Pratt.PrattFKLState P)
      (T : Finset ℕ) (hT : T ⊆ P)
      (hh : ∀ p ∈ T, n < p ∧ p ≤ 2*n)
      (L : Finset ℕ) (hLP : L ⊆ P) (hL : ∀ p ∈ L, (p:ℝ) ≤ Real.sqrt n)
      (bad : Pratt.PrattFKLState L → Finset (ℕ → ℕ)),
      (∀ e, ((bad e).card:ℝ) ≤ (∏ p ∈ T,p:ℕ) * Real.exp (-(n:ℝ)/20)) →
      let W := sourceLightFinset hP h2 (4*n) b n ((n:ℝ)^2) ((1/10000)*n)
      let ep := smoothHistoryEndpoint hP (4*n) b
      let isBad := fun x => actualTargetVector T hT (ep x) ∈ bad (restrictFKLState hLP (ep x))
      (∑ x ∈ W.filter isBad, smoothHistoryWeight hP (4*n) b x) ≤ ENNReal.ofReal (1/131072) := by
  have hr := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),hr.eventually actual_literal_bad_prefix_budget,
    hr.eventually actual_low_state_count_source] with n hn he hl
  intro P hP h2 b T hT hh L hLP hL bad hBad W ep isBad
  letI (p : L) : Fact p.val.Prime := ⟨hP _ (hLP p.property)⟩
  let U : Finset (Pratt.PrattFKLState L) := Finset.univ
  have hCount : (U.card:ℝ) ≤ Real.exp ((n:ℝ)/100) := by
    simpa [U] using hl L (fun p hp => hP p (hLP hp)) inferInstance hL
  have hp := source_prime_product_le_two_pow (by omega : 0 < n) T
    (fun p hp => ⟨hP p (hT hp),hh p hp⟩)
  have H := he P hP h2 (4*n) b T hT W _ U bad
    (fun x => restrictFKLState hLP (ep x)) (fun x => actualTargetVector T hT (ep x))
    (fun x hx => (mem_sourceLightFinset hP h2 _ b _ _ _ x).mp hx) hp hCount
    (fun e _ => hBad e) (by
      intro x hx p hp
      simp [actualTargetVector,hp,ep,Nat.ModEq.refl])
  simpa [U,isBad] using H

#print axioms mem_sourceLightFinset
#print axioms actual_literal_prefix_with_low_states
end
end QuantitativePratt
