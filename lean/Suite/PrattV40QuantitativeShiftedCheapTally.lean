import Suite.PrattV40QuantitativeShiftedBlockMoment
import Suite.PrattV40QuantitativeShiftedOldWordCount

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceFullWordLog (l : List ℕ) : ℝ := (l.map (fun m : ℕ => Real.log (m:ℝ))).sum

theorem sourceCappedWordCost_nonneg (A : ℝ) (hA : 0≤A) (l : List ℕ) :
    0≤sourceCappedWordCost A l := by
  induction l with
  | nil => simp [sourceCappedWordCost]
  | cons m l ih =>
    have hm : 0≤Real.log (m:ℝ) := by
      rcases Nat.eq_zero_or_pos m with rfl|hm
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hm)
    exact add_nonneg (le_min hm hA) ih

theorem sourceCappedWordCost_le_log (A : ℝ) (l : List ℕ) :
    sourceCappedWordCost A l≤sourceFullWordLog l := by
  induction l with
  | nil => rfl
  | cons m l ih => exact add_le_add (min_le_left _ _) ih

theorem source_block_cost_tally (B : ℕ) (A μ : ℝ) (hA : 0≤A) (hμ : 0<μ) :
    ∀ k (w : List ℕ),k*B≤w.length →
      ((k-sourceBlockTally B (fun l=>sourceCappedWordCost A l≤μ*B) k w:ℕ):ℝ)* (μ*B)≤
        sourceCappedWordCost A w := by
  intro k
  induction k with
  | zero =>
    intro w _
    simpa [sourceBlockTally] using sourceCappedWordCost_nonneg A hA w
  | succ k ih =>
    intro w hW
    let I := w.take B
    let J := w.drop B
    let r := sourceBlockTally B (fun l=>sourceCappedWordCost A l≤μ*B) k J
    have hr : ∀ k v, sourceBlockTally B (fun l=>sourceCappedWordCost A l≤μ*B) k v≤k := by
      intro k
      induction k with
      | zero => simp [sourceBlockTally]
      | succ k ih' =>
        intro v
        have H := ih' (v.drop B)
        simp only [sourceBlockTally]
        split <;> omega
    have hrk : r≤k := hr k J
    have hBB : k*B+B≤w.length := by simpa [Nat.succ_mul] using hW
    have hJ : k*B ≤ J.length := by
      dsimp only [J]
      rw [List.length_drop]
      omega
    have hR := ih J hJ
    have hSplit : sourceCappedWordCost A w = sourceCappedWordCost A I + sourceCappedWordCost A J := by
      have hE := congrArg (sourceCappedWordCost A) (List.take_append_drop B w)
      simpa [sourceCappedWordCost,I,J,List.map_append,List.sum_append] using hE.symm
    rw [hSplit]
    change ((k+1-((if sourceCappedWordCost A I≤μ*B then 1 else 0)+r):ℕ):ℝ)*(μ*B)≤_
    by_cases hp : sourceCappedWordCost A I≤μ*B
    · rw [if_pos hp,show k+1-(1+r)=k-r by omega]
      exact hR.trans (le_add_of_nonneg_left (sourceCappedWordCost_nonneg A hA I))
    · rw [if_neg hp,zero_add,show k+1-r=(k-r)+1 by omega,Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add hR (le_of_not_ge hp)).trans_eq (add_comm _ _)

theorem source_budget_forces_cheap_half (B : ℕ) (hB : 0<B) (A μ : ℝ)
    (hA : 0≤A) (hμ : 0<μ) (k r : ℕ) (hk : 1≤k) (hr : r<B) (l : List ℕ)
    (hL : l.length=r+k*B) (hBudget : sourceFullWordLog l≤μ/4*(r+k*B:ℕ)) :
    k≤2*sourceBlockTally B (fun l=>sourceCappedWordCost A l≤μ*B) k l := by
  let n := sourceBlockTally B (fun l=>sourceCappedWordCost A l≤μ*B) k l
  by_contra! h
  have hns : n≤k := by omega
  have H := (source_block_cost_tally B A μ hA hμ k l (by rw [hL]; omega)).trans
    ((sourceCappedWordCost_le_log A l).trans hBudget)
  rw [Nat.cast_add,Nat.cast_mul] at H
  have Hhalf : (r:ℝ)+(k:ℝ)*B≤2*(k:ℝ)*B := by
    have h1 : (1:ℝ)≤k := by exact_mod_cast hk
    have hB' : (0:ℝ)≤B := Nat.cast_nonneg _
    have rB : (r:ℝ)≤B := by exact_mod_cast hr.le
    nlinarith [mul_le_mul_of_nonneg_right h1 hB']
  have H' := H.trans (mul_le_mul_of_nonneg_left Hhalf (by positivity : 0≤μ/4))
  have hDen : 0<μ*(B:ℝ) := mul_pos hμ (by exact_mod_cast hB)
  have H'' : ((k-n:ℕ):ℝ)≤(k:ℝ)/2 := by
    apply le_of_mul_le_mul_right _ hDen
    convert H' using 1 <;> ring
  have H''' : 2*(k-n)≤k := by
    exact_mod_cast (show 2*((k-n:ℕ):ℝ)≤(k:ℝ) by linarith)
  omega

#print axioms source_budget_forces_cheap_half
end
end QuantitativePratt
