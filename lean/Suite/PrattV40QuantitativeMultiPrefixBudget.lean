import Suite.PrattV40QuantitativeCanonicalPrefix
import Mathlib.Data.Complex.ExponentialBounds

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

def SourceMultiPrefixBudget {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (k : ℕ) (b : Pratt.PrattFKLState P) (base scale eta : ℝ) (t : SmoothHistory P hP k b) : Prop :=
  let w := smoothHistoryWord hP k b t
  let C := (w.map (fun m : ℕ => Real.log (m:ℝ))).sum
  3*scale ≤ C ∧ C ≤ scale^2 ∧
    (w.map (highPrimeCost (Real.sqrt (Real.log base)))).sum ≤ eta*scale

theorem sourceBandCost_mono_high (a b : ℝ) (ha : 0 < a) (h : a ≤ b) (m : ℕ) :
    sourceBandCost b m ≤ highPrimeCost (Real.sqrt (Real.log a)) m := by
  unfold sourceBandCost highPrimeCost
  have hlog : Real.sqrt (Real.log a) ≤ Real.sqrt (Real.log b) :=
    Real.sqrt_le_sqrt (Real.log_le_log ha h)
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p hp _ => by
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)))
  intro p hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,hlog.trans_lt (Finset.mem_filter.mp hp).2.1⟩

theorem source_multi_prefix_implies_light {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (k : ℕ) (b : Pratt.PrattFKLState P) (base scale eta : ℝ) (t : SmoothHistory P hP k b)
    (hbase : 0 < base) (hscale : base ≤ scale)
    (h : SourceMultiPrefixBudget hP k b base scale eta t) :
    SourceLightBudget hP k b scale (scale^2) (eta*scale) t := by
  refine ⟨h.2.1,?_⟩
  apply le_trans _ h.2.2
  generalize smoothHistoryWord hP k b t = w
  induction w with
  | nil => rfl
  | cons m w ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (sourceBandCost_mono_high base scale hbase hscale m) ih

theorem multi_prime_product_le_exp_three {n : ℕ} (hn : 0 < n) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ n < p ∧ p ≤ 2*n) :
    ((∏ p ∈ T,p:ℕ):ℝ) ≤ Real.exp (3*n) := by
  have hp := source_prime_product_le_two_pow hn T hT
  have hr : ((∏ p ∈ T,p:ℕ):ℝ) ≤ (2:ℝ)^(4*n) := by exact_mod_cast hp
  apply hr.trans
  rw [← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h2 : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ n by positivity)]

#print axioms source_multi_prefix_implies_light
#print axioms multi_prime_product_le_exp_three
end
end QuantitativePratt
