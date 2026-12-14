import Suite.PrattV40QuantitativeHistoryLaw

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceSmoothTransition {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (b a : Pratt.PrattFKLState P) : ℝ≥0∞ :=
  ∑' u : SmoothChoice P hP b,if smoothChoiceNext u=a then smoothChoiceWeight u else 0

def sourceSmoothStationary {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (ν : Pratt.PrattFKLState P→ℝ≥0∞) : Prop :=
  (∑' b,ν b)=1 ∧ ∀ a,(∑' b,ν b*sourceSmoothTransition hP b a)=ν a

theorem source_smooth_stationary_push {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (ν : Pratt.PrattFKLState P→ℝ≥0∞) (hν : sourceSmoothStationary hP ν)
    (f : Pratt.PrattFKLState P→ℝ≥0∞) :
    (∑' b,ν b*(∑' u : SmoothChoice P hP b,smoothChoiceWeight u*f (smoothChoiceNext u)))=
      ∑' b,ν b*f b := by
  have hTest (b : Pratt.PrattFKLState P) (u : SmoothChoice P hP b) :
      smoothChoiceWeight u*f (smoothChoiceNext u) =
        ∑' a : Pratt.PrattFKLState P, if smoothChoiceNext u=a then smoothChoiceWeight u*f a else 0 := by
    symm
    apply (tsum_eq_single (smoothChoiceNext u) (fun a ha=>by
      exact if_neg (Ne.symm ha))).trans
    simp
  simp_rw [hTest]
  have hSwap (b : Pratt.PrattFKLState P) :
      (∑' u : SmoothChoice P hP b,∑' a : Pratt.PrattFKLState P,
        if smoothChoiceNext u=a then smoothChoiceWeight u*f a else 0) =
        ∑' a, sourceSmoothTransition hP b a * f a := by
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro a
    rw [sourceSmoothTransition,← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro u
    split_ifs <;> simp
  simp_rw [hSwap,← ENNReal.tsum_mul_left,← mul_assoc]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  rw [ENNReal.tsum_mul_right,hν.2 a]

def sourceSmoothChoiceMean {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (cost : ℕ→ℝ≥0∞) (b : Pratt.PrattFKLState P) : ℝ≥0∞ :=
  ∑' u : SmoothChoice P hP b,smoothChoiceWeight u*cost (smoothChoiceMultiplier u)

def sourceSmoothHistoryMean {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (cost : ℕ→ℝ≥0∞) (n : ℕ) (b : Pratt.PrattFKLState P) : ℝ≥0∞ :=
  ∑' v : SmoothHistory P hP n b,
    smoothHistoryWeight hP n b v*((smoothHistoryWord hP n b v).map cost).sum

theorem source_smooth_history_mean_succ {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (cost : ℕ→ℝ≥0∞) (n : ℕ) (b : Pratt.PrattFKLState P) :
    sourceSmoothHistoryMean hP cost (n+1) b =
      sourceSmoothChoiceMean hP cost b +
        ∑' u : SmoothChoice P hP b,smoothChoiceWeight u*
          sourceSmoothHistoryMean hP cost n (smoothChoiceNext u) := by
  unfold sourceSmoothHistoryMean sourceSmoothChoiceMean
  change (∑' v : Σ u : SmoothChoice P hP b,SmoothHistory P hP n (smoothChoiceNext u),
    (smoothChoiceWeight v.1*smoothHistoryWeight hP n (smoothChoiceNext v.1) v.2)*
      (cost (smoothChoiceMultiplier v.1)+((smoothHistoryWord hP n (smoothChoiceNext v.1) v.2).map cost).sum))=_
  rw [ENNReal.tsum_sigma']
  have H (u : SmoothChoice P hP b) (v : SmoothHistory P hP n (smoothChoiceNext u)) :
      (smoothChoiceWeight u*smoothHistoryWeight hP n (smoothChoiceNext u) v)*
      (cost (smoothChoiceMultiplier u)+((smoothHistoryWord hP n (smoothChoiceNext u) v).map cost).sum) =
        (smoothChoiceWeight u*cost (smoothChoiceMultiplier u))*smoothHistoryWeight hP n (smoothChoiceNext u) v+
        smoothChoiceWeight u*(smoothHistoryWeight hP n (smoothChoiceNext u) v*
          ((smoothHistoryWord hP n (smoothChoiceNext u) v).map cost).sum) := by
    rw [mul_add]
    congr 1 <;> ac_rfl
  simp_rw [H,ENNReal.tsum_add,ENNReal.tsum_mul_left,smoothHistoryLaw_total,mul_one]

theorem source_smooth_stationary_actual_mean {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (ν : Pratt.PrattFKLState P→ℝ≥0∞) (hν : sourceSmoothStationary hP ν)
    (cost : ℕ→ℝ≥0∞) :
    ∀ n : ℕ,(∑' b,ν b*sourceSmoothHistoryMean hP cost n b) =
      (n:ℝ≥0∞)*(∑' b,ν b*sourceSmoothChoiceMean hP cost b) := by
  intro n
  induction n with
  | zero => simp [sourceSmoothHistoryMean,smoothHistoryWord]
  | succ n ih =>
    simp_rw [source_smooth_history_mean_succ hP cost n,mul_add,ENNReal.tsum_add]
    rw [source_smooth_stationary_push hP ν hν,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

#print axioms source_smooth_stationary_actual_mean
end
end QuantitativePratt
