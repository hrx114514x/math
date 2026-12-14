import Suite.FKSGroupGainFiberAverage

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {I F : Type} [Fintype I] [DecidableEq F] [Fintype F]

def gainDoubleFiberAverage (sample : I→Finset F) (p : I→ℝ) (a : I→I→ℝ)
    (s t : Finset F) : ℝ :=
  gainFiberAverage sample p (fun i => gainFiberAverage sample p (a i) t) s

theorem gain_fiberAverage_lower_balance (sample : I→Finset F)
    (p a : I→ℝ) (L : Finset F→ℝ) (hp : ∀ i,0≤p i)
    (hL : ∀ i,0<p i→L (sample i)≤a i)
    (s : Finset F) (hs : 0<pushWeights sample p s) :
    L s≤gainFiberAverage sample p a s := by
  unfold gainFiberAverage
  apply (le_div_iff₀ hs).mpr
  unfold pushWeights
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases H : sample i=s
  · rw [if_pos H,if_pos H,mul_comm (L s)]
    by_cases hpz : p i=0
    · simp [hpz]
    · have HX := hL i (lt_of_le_of_ne (hp i) (Ne.symm hpz))
      rw [H] at HX
      exact mul_le_mul_of_nonneg_left HX (hp i)
  · simp [H]

theorem gain_doubleFiberAverage_row (sample : I→Finset F) (p : I→ℝ)
    (a : I→I→ℝ) (hp : ∀ i,0≤p i) (s : Finset F) :
    (∑ t,pushWeights sample p t*gainDoubleFiberAverage sample p a s t)=
      gainFiberAverage sample p (fun i => ∑ j,p j*a i j) s := by
  classical
  unfold gainDoubleFiberAverage
  have H (t : Finset F) :
      pushWeights sample p t*gainFiberAverage sample p
        (fun i => gainFiberAverage sample p (a i) t) s =
      (∑ i,if sample i=s then p i*(pushWeights sample p t*
        gainFiberAverage sample p (a i) t) else 0)/pushWeights sample p s := by
    unfold gainFiberAverage
    rw [← mul_div_assoc,Finset.mul_sum]
    simp only [mul_ite,mul_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : sample i=s <;> simp [h] <;> ring
  simp_rw [H,← Finset.sum_div]
  unfold gainFiberAverage
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases HI : sample i=s
  · simp only [if_pos HI,← Finset.mul_sum]
    change p i*(∑ t,pushWeights sample p t*gainFiberAverage sample p (a i) t)=_
    rw [gain_fiberAverage_expectation sample p (a i) hp]
  · simp [HI]

theorem gain_doubleFiberAverage_expectation (sample : I→Finset F)
    (p : I→ℝ) (a : I→I→ℝ) (hp : ∀ i,0≤p i) :
    (∑ s,pushWeights sample p s*(∑ t,pushWeights sample p t*
      gainDoubleFiberAverage sample p a s t))=∑ i,p i*(∑ j,p j*a i j) := by
  simp_rw [gain_doubleFiberAverage_row sample p a hp]
  exact gain_fiberAverage_expectation sample p _ hp

#print axioms gain_fiberAverage_lower_balance
#print axioms gain_doubleFiberAverage_expectation
end
end FKS
