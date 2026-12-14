import Suite.FKSGroupGainHighProjection

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {I F : Type} [Fintype I] [DecidableEq F] [Fintype F]

def gainFiberAverage (sample : I→Finset F) (p a : I→ℝ) (s : Finset F) : ℝ :=
  (∑ i,if sample i=s then p i*a i else 0)/(pushWeights sample p s)

theorem gain_fiberAverage_mass (sample : I→Finset F) (p a : I→ℝ) (hp : ∀ i,0≤p i)
    (s : Finset F) :
    pushWeights sample p s*gainFiberAverage sample p a s =
      ∑ i,if sample i=s then p i*a i else 0 := by
  classical
  unfold gainFiberAverage
  by_cases H : pushWeights sample p s=0
  · rw [H,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : sample i=s
    · rw [if_pos h]
      have HX : p i≤pushWeights sample p s := by
        unfold pushWeights
        let f (j : I) := if sample j=s then p j else 0
        have hn : ∀ j∈(Finset.univ : Finset I),0≤f j := by
          intro j _
          unfold f
          split <;> simp [hp]
        have HH := Finset.single_le_sum hn (Finset.mem_univ i)
        simpa only [f,if_pos h] using HH
      rw [H] at HX
      rw [le_antisymm HX (hp i),zero_mul]
    · exact if_neg h
  · field_simp

theorem gain_fiberAverage_expectation (sample : I→Finset F) (p a : I→ℝ)
    (hp : ∀ i,0≤p i) :
    (∑ s,pushWeights sample p s*gainFiberAverage sample p a s)=∑ i,p i*a i := by
  classical
  simp_rw [gain_fiberAverage_mass sample p a hp]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

/-- Re-index a genuine outcome-dependent payment without erasing its
lower-price data: only the payment is averaged inside each high fiber. -/
theorem gain_fiberAverage_majorizes (sample : I→Finset F) (p a : I→ℝ)
    (b : Finset F→ℝ) (hp : ∀ i,0≤p i)
    (hb : ∀ i,0<p i→a i≤b (sample i)) :
    ∀ s,0<pushWeights sample p s→gainFiberAverage sample p a s≤b s := by
  intro s hs
  unfold gainFiberAverage
  apply (div_le_iff₀ hs).mpr
  unfold pushWeights
  rw [mul_comm (b s),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases H : sample i=s
  · rw [if_pos H,if_pos H]
    by_cases h : p i=0
    · simp [h]
    · have H' := hb i (lt_of_le_of_ne (hp i) (Ne.symm h))
      rw [H] at H'
      exact mul_le_mul_of_nonneg_left H' (hp i)
  · simp [H]

#print axioms gain_fiberAverage_expectation
#print axioms gain_fiberAverage_majorizes
end
end FKS
