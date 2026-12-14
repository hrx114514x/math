import Suite.PrattResumeSparseActualPropagation

namespace Pratt
open scoped BigOperators Classical
noncomputable section

private theorem sparse_union_sum_bound {α β : Type} [DecidableEq β]
    (f : β→ℝ) (h : ∀ r,0≤f r) (A : Finset α) (B : α→Finset β) :
    (∑ i∈A.biUnion B,f i)≤∑ a∈A,∑ i∈B a,f i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    have E : (∑ i∈B a ∪ A.biUnion B,f i) ≤ (∑ i∈B a,f i)+(∑ i∈A.biUnion B,f i) := by
      rw [←Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>h i))
    exact E.trans (add_le_add_left ih _)

def prattSparsePropagatedPowerLabels (X Y k H : ℕ) : Finset ℕ :=
  (Finset.range (H+1)).biUnion fun j =>
    (prattSparseBadPowerLabels X Y k).biUnion fun q =>prattSparseTerminals X q j

theorem prattSparseUnweightedCap_ge_one (X : ℕ) : 1≤prattSparseUnweightedCap X := by
  have o : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have P := Real.log_nonneg (le_max_left (1:ℝ) (Real.log (X:ℝ)/Real.log 2))
  unfold prattSparseUnweightedCap
  have h : 0≤(250000*Real.exp 2)/Real.log 2*(1+Real.log (max 1 (Real.log (X:ℝ)/Real.log 2))) := by
    positivity
  linarith

/-- Literal union over all continuation lengths through H. Each
reachable terminal is counted once even when many roots or words
reach it. The propagated arithmetic exclusion is a real finite set. -/
theorem pratt_sparse_total_propagated_seed_mass (X Y k H : ℕ)
    (hX : 2≤X) (hY : 2≤Y) (hk : 2≤k) :
    (∑ p∈prattSparsePropagatedPowerLabels X Y k H,1/(p:ℝ))≤
      (H+1:ℕ)*(prattSparseUnweightedCap X)^H*
        ((1+Real.log (X:ℝ))*(2*(1/(Y:ℝ)^(k-1)))) := by
  let C := (1+Real.log (X:ℝ))*(2*(1/(Y:ℝ)^(k-1)))
  let K := prattSparseUnweightedCap X
  have L := Real.log_nonneg (show (1:ℝ)≤X by exact_mod_cast (show 1≤X by omega))
  have C0 : 0≤C := by dsimp [C]; positivity
  have K1 : 1≤K := prattSparseUnweightedCap_ge_one X
  unfold prattSparsePropagatedPowerLabels
  refine (sparse_union_sum_bound (fun p : ℕ=>1/(p:ℝ)) (fun p=>by positivity) _ _).trans ?_
  calc
    _≤∑ _j∈Finset.range (H+1),K^H*C := by
      apply Finset.sum_le_sum
      intro j hj
      have jH : j≤H := by have := Finset.mem_range.mp hj; omega
      exact (pratt_sparse_propagated_actual_seed_mass X Y k j hX hY hk).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ K1 jH) C0)
    _=_ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc,K,C]

theorem pratt_sparse_propagated_word_membership (X Y k H q : ℕ) (w : List ℕ)
    (W : cutoffPrimeWord 2 q w) (hX : readPrimePath q w≤X) (hH : w.length≤H)
    (hq : q∈prattSparseBadPowerLabels X Y k) :
    readPrimePath q w∈prattSparsePropagatedPowerLabels X Y k H :=
  Finset.mem_biUnion.mpr ⟨w.length,Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨q,hq,pratt_sparse_terminal_mem_of_word X q w W hX⟩⟩

#print axioms pratt_sparse_total_propagated_seed_mass
end
end Pratt
