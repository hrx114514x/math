import Suite.PrattResumeEarlyRetainedPrimeRows
import Suite.PrattResumeEarlyUnrestrictedRow

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Finite short-word mass with a node-dependent multiplier cost.
The proof pays each actual transition, not an independent product
measure on repeated prime labels. -/
def prattEarlyVariableRunWeight (f : ℕ→ℕ→ℝ) (q : ℕ) : List ℕ→ℝ
  | [] => 1
  | m::u => f q m*prattEarlyVariableRunWeight f (m*q+1) u

theorem pratt_early_variable_run_sum (S : Finset ℕ) (ok : ℕ→ℕ→Prop)
    (f : ℕ→ℕ→ℝ) (R : ℝ) (hR : 0≤R)
    (h0 : ∀ q m,ok q m→0≤f q m)
    (hRow : ∀ q,(∑ m∈S.filter (ok q),f q m)≤R)
    (j q : ℕ) :
    (∑ u∈prattEarlyRunWordsIn S ok j q,prattEarlyVariableRunWeight f q u)≤R^j := by
  induction j generalizing q with
  | zero => simp [prattEarlyRunWordsIn,prattEarlyVariableRunWeight]
  | succ j ih =>
    let B (m : ℕ) := (prattEarlyRunWordsIn S ok j (m*q+1)).image (List.cons m)
    have hDisj : (↑(S.filter (ok q)):Set ℕ).PairwiseDisjoint B := by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro u hau hbu
      obtain ⟨ua,_,rfl⟩ := Finset.mem_image.mp hau
      obtain ⟨ub,_,E⟩ := Finset.mem_image.mp hbu
      exact hab (List.cons.inj E).1.symm
    change (∑ u∈(S.filter (ok q)).biUnion B,prattEarlyVariableRunWeight f q u)≤_
    rw [Finset.sum_biUnion hDisj,pow_succ']
    calc
      _ ≤ ∑ m∈S.filter (ok q),f q m*R^j := by
        apply Finset.sum_le_sum
        intro m hm
        unfold B
        rw [Finset.sum_image (fun a _ b _ h=>(List.cons.inj h).2)]
        simp only [prattEarlyVariableRunWeight,←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih _) (h0 _ _ (Finset.mem_filter.mp hm).2)
      _ ≤ _ := by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hRow q) (pow_nonneg hR _)

theorem pratt_early_variable_weight_actual_terminal
    (σ : ℝ) {q p : ℕ} {u : List ℕ} (hq : q.Prime)
    (h : PrattEarlyShortWord q p u) :
    prattEarlyVariableRunWeight (fun q m=>prattEarlyWeightRatio σ q (m*q+1)) q u =
      prattEarlyWeightRatio σ q p := by
  have hNZ (r : ℕ) (hr : r.Prime) : prattEarlyRowWeight σ (r:ℝ)≠0 := by
    unfold prattEarlyRowWeight
    exact ne_of_gt (div_pos (by norm_num) (mul_pos (by exact_mod_cast hr.pos)
      (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hr.one_lt)) _)))
  induction h with
  | empty q =>
    simp [prattEarlyVariableRunWeight,prattEarlyWeightRatio,hNZ _ hq]
  | @cons q p m u hQ hP hm hS hTail ih =>
    simp only [prattEarlyVariableRunWeight]
    rw [ih hP]
    unfold prattEarlyWeightRatio
    have hM := hNZ (m*q+1) hP
    push_cast at hM ⊢
    field_simp [hNZ _ hQ,hM] <;> ring

#print axioms pratt_early_variable_run_sum
#print axioms pratt_early_variable_weight_actual_terminal
end
end Pratt
