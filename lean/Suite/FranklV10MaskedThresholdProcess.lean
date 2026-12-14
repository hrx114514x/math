import Suite.FranklV10MaskedThreshold
import Suite.FranklV10MaskedConcreteChain

namespace FranklV10MaskedThresholdProcess
open Finset FranklV10MaskedThreshold FranklV10MaskedConcreteChain
noncomputable section

def bernoulliMass (b : ℝ) (v : Bool) := if v then b else 1-b

def samplePair (x : (k : ℕ)→History k→ℝ) (b : ℕ→ℝ) :
    (k : ℕ)→History k→History k→ℝ
  | 0, _, _ => 1
  | k+1, u, v => samplePair x b k u.1 v.1*thresholdCell (x k u.1) (b k) u.2 v.2

def sampleLeft (x : (k : ℕ)→History k→ℝ) :
    (k : ℕ)→History k→ℝ
  | 0, _ => 1
  | k+1, u => sampleLeft x k u.1*bernoulliMass (x k u.1) u.2

def sampleRight (b : ℕ→ℝ) :
    (k : ℕ)→History k→ℝ
  | 0, _ => 1
  | k+1, v => sampleRight b k v.1*bernoulliMass (b k) v.2

/-- The left path has exactly the intended history-dependent law. -/
theorem sample_left_law (x : (k : ℕ)→History k→ℝ) (b : ℕ→ℝ)
    (k : ℕ) (u : History k) :
    ∑ v : History k,samplePair x b k u v=sampleLeft x k u := by
  induction k with
  | zero =>
    change (∑ _ : Unit,(1:ℝ))=1
    simp
  | succ k ih =>
    change (∑ v : History k × Bool,
      samplePair x b k u.1 v.1*thresholdCell (x k u.1) (b k) u.2 v.2) =
        sampleLeft x k u.1*bernoulliMass (x k u.1) u.2
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum,thresholdCell_sum_left,bernoulliMass,← sum_mul,ih]

/-- The comparison path is a product of the fixed coordinate
threshold probabilities, even though the first path is adaptive. -/
theorem sample_right_law (x : (k : ℕ)→History k→ℝ) (b : ℕ→ℝ)
    (k : ℕ) (v : History k) :
    ∑ u : History k,samplePair x b k u v=sampleRight b k v := by
  induction k with
  | zero =>
    change (∑ _ : Unit,(1:ℝ))=1
    simp
  | succ k ih =>
    change (∑ u : History k × Bool,
      samplePair x b k u.1 v.1*thresholdCell (x k u.1) (b k) u.2 v.2) =
        sampleRight b k v.1*bernoulliMass (b k) v.2
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum,thresholdCell_sum_right,bernoulliMass,← sum_mul,ih]

/-- Exact excess-mask probability at a single adaptive step, averaged
under the actual left-path predictor distribution. -/
theorem sample_excess (x : (k : ℕ)→History k→ℝ) (b : ℕ→ℝ) (k : ℕ) :
    (∑ u : History k,∑ v : History k,samplePair x b (k+1) (u,true) (v,false)) =
      ∑ u : History k,sampleLeft x k u*max (x k u-b k) 0 := by
  apply sum_congr rfl
  intro u _
  change (∑ v : History k,samplePair x b k u v*max (x k u-b k) 0)=_
  rw [← sum_mul,sample_left_law]

end
end FranklV10MaskedThresholdProcess
#print axioms FranklV10MaskedThresholdProcess.sample_left_law
#print axioms FranklV10MaskedThresholdProcess.sample_right_law
#print axioms FranklV10MaskedThresholdProcess.sample_excess
