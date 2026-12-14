import Suite.PrattV40QuantitativeLiteralLight
import Mathlib.Data.Complex.ExponentialBounds

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

def smoothTruncatedWordCost (A : ℝ) (w : List ℕ) : ℝ :=
  (w.map (fun m : ℕ => min (Real.log (m:ℝ)) A)).sum

theorem smooth_truncated_cost_base_list (A : ℝ) (hA : 1 ≤ A) (w : List ℕ)
    (hw : ∀ m ∈ w, 2 ≤ m) :
    (3/5:ℝ)*(w.length:ℝ) ≤ smoothTruncatedWordCost A w := by
  induction w with
  | nil => simp [smoothTruncatedWordCost]
  | cons m w ih =>
    have h2 : (2:ℝ) ≤ m := by exact_mod_cast hw m (List.mem_cons_self ..)
    have hlog := Real.log_le_log (by norm_num : 0 < (2:ℝ)) h2
    have h1 : 3/5 ≤ min (Real.log (m:ℝ)) A :=
      le_min (by linarith [Real.log_two_gt_d9]) (by linarith)
    have hTail := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,smoothTruncatedWordCost,List.map_cons,List.sum_cons]
    unfold smoothTruncatedWordCost at hTail
    linarith

/-- Literal §6 j=0, for every actual starting state and every nonempty
true history. Its deficient event has probability exactly zero. -/
theorem actual_geometric_stage_zero {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    (k : ℕ) (hk : 0 < k) (b : Pratt.PrattFKLState P) (A : ℝ) (hA : 1 ≤ A) :
    (∑' t : SmoothHistory P hP k b,
      if smoothTruncatedWordCost A (smoothHistoryWord hP k b t) ≤ (1/2:ℝ)*k
      then smoothHistoryWeight hP k b t else 0) = 0 := by
  have h (t : SmoothHistory P hP k b) :
      ¬ smoothTruncatedWordCost A (smoothHistoryWord hP k b t) ≤ (1/2:ℝ)*k := by
    have hh := smooth_truncated_cost_base_list A hA _ (smoothHistoryWord_all_ge_two hP h2 k b t)
    rw [smoothHistoryWord_length] at hh
    have hkc : (0:ℝ) < k := by exact_mod_cast hk
    linarith
  simp only [h,if_false,tsum_zero]

#print axioms actual_geometric_stage_zero
end
end QuantitativePratt

