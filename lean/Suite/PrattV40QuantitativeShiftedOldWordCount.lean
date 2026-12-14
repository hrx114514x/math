import Suite.PrattV40QuantitativeLiteralWordIntervalCost
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

def sourceCappedWordCost (A : ℝ) (w : List ℕ) : ℝ :=
  (w.map (fun m : ℕ => min (Real.log (m:ℝ)) A)).sum

theorem source_shifted_old_deficiency_count (w : List ℕ) (W : Finset ℕ)
    (a l : ℕ) (A μ : ℝ) (hW : ∀ i ∈ W,i+a+l ≤ w.length) :
    ((W.filter (fun i => (∑ j ∈ Finset.Ico (i+a) (i+a+l),
          min (Real.log ((w[j]?.getD 1):ℝ)) A) ≤ μ*l)).card:ℝ) ≤
      (((Finset.range (w.length-l+1)).filter (fun i =>
        sourceCappedWordCost A ((w.drop i).take l) ≤ μ*l)).card:ℝ) := by
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn (fun i => i+a) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h)
  intro i hi
  obtain ⟨hiW,hCost⟩ := Finset.mem_filter.mp hi
  have hfit := hW i hiW
  change i+a ∈ _
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
  unfold sourceCappedWordCost
  rw [literal_list_subword_cost_sum w 1 (fun m : ℕ => min (Real.log (m:ℝ)) A) (i+a) l hfit]
  exact hCost

theorem sourceCappedWordCost_eq_index_sum (w : List ℕ) (A : ℝ) :
    sourceCappedWordCost A w =
      ∑ i ∈ Finset.range w.length,min (Real.log ((w[i]?.getD 1):ℝ)) A := by
  have H := literal_list_subword_cost_sum w 1
    (fun m : ℕ => min (Real.log (m:ℝ)) A) 0 w.length (by omega)
  simpa only [sourceCappedWordCost,zero_add,List.drop_zero,List.take_length,Nat.Ico_zero_eq_range] using H

#print axioms source_shifted_old_deficiency_count
#print axioms sourceCappedWordCost_eq_index_sum
end
end QuantitativePratt
