import Suite.FranklV10MaskedFixedThresholdLaw
import Suite.FranklV10MaskedComparedMask

namespace FranklV10MaskedFixedThresholdBound
open Finset Set FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedInfoLocal
open FranklV10MaskedWorld FranklV10MaskedSubsetDeficit FranklV10MaskedSubsetIdentity FranklV10MaskedSubsetSharp
open FranklV10MaskedThresholdProcess FranklV10MaskedThresholdActual FranklV10MaskedThresholdProbability
open FranklV10MaskedFixedThresholdLaw FranklV10MaskedComparedMask
noncomputable section
variable {U V : Type*}

def comparisonDeficit (Y : Words V) (b₀ : ℕ→ℝ) (n : ℕ) :=
  ∑ v : History n,sampleRight b₀ n v*subsetTotalCorrelation Y.support Y.mass
    (fun (w : V) (j : Fin n) => Y.bit w j) (historyMask v)

def comparisonCost (X : Words U) (Y : Words V) (b₀ : ℕ→ℝ) (n : ℕ) :=
  ∑ i : Fin n,informationWith Y.support Y.mass (fun (v : V) (j : Fin n) => Y.bit v j) (univ.erase i) i*
    (∑ a : History (i:ℕ),prefixMass X.support X.mass X.bit i a*
      max (nextForecast X.support X.mass X.bit i a-b₀ i) 0)

/-- Theorem 2's exact compared-mask correction for a fixed revealed
priority order and any deterministic threshold schedule, with an actual
normalized common-threshold coupling and exact forecast excess charges.
The unconditional random-priority integration is separate. -/
theorem fixed_threshold_bound (X : Words U) (Y : Words V) (n : ℕ) {s t a b : ℝ}
    (b₀ : ℕ→ℝ) (hb₀ : ∀ i,b₀ i∈Icc (0:ℝ) 1)
    (ha : 0≤a) (ha' : a≤1) (hb : 0<b) (hb' : b<1)
    (hs : ∀ i : Fin n,siteRate X.support X.mass X.bit i=s)
    (ht : ∀ i : Fin n,siteRate Y.support Y.mass Y.bit i=t) :
    base X Y n+maskC a b*max
      (s*((n:ℝ)*bitEntropy t-prefixEntropy Y.support Y.mass Y.bit n)-
        comparisonDeficit Y b₀ n-softLoss X Y n a b-tail X Y n b-comparisonCost X Y b₀ n) 0
      ≤outEntropy X Y n := by
  let D := subsetTotalCorrelation Y.support Y.mass (fun (v : V) (i : Fin n) => Y.bit v i)
  have h₀ (w : History n×History n) : 0≤actualPair X b₀ n w :=
    (actual_joint_is_probability X.support X.mass X.bit X.nn X.prob b₀ hb₀ n).1 w.1 w.2
  have h₁ := joint_first_mask_expectation X b₀ n D
  have hh := convex_comparison_mask_bound X Y n ha ha' hb hb' hs ht univ
    (actualPair X b₀ n) (fun w _ => h₀ w) (fun w => historyMask w.1) (fun w => historyMask w.2) h₁
  dsimp only at hh
  change base X Y n+maskC a b*
      max (s*((n:ℝ)*bitEntropy t-prefixEntropy Y.support Y.mass Y.bit n)-
        (∑ w : History n×History n,actualPair X b₀ n w*D (historyMask w.2))-
          softLoss X Y n a b-tail X Y n b-_) 0≤outEntropy X Y n at hh
  rw [joint_second_mask_expectation X b₀ n D] at hh
  simp_rw [joint_mask_excess X b₀ n] at hh
  exact hh

end
end FranklV10MaskedFixedThresholdBound
#print axioms FranklV10MaskedFixedThresholdBound.fixed_threshold_bound
