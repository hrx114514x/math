import Suite.PrattResumeSparseUnweightedActualRow
import Suite.PrattResumePressureSparseActualHighWitness

namespace Pratt
open scoped BigOperators Classical
noncomputable section

private theorem sparse_sum_union_le {α : Type} [DecidableEq α] (f : α→ℝ) (h : ∀ i,0≤f i)
    (A B : Finset α) : (∑ i∈A∪B,f i)≤(∑ i∈A,f i)+(∑ i∈B,f i) := by
  classical
  rw [←Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>h i))

private theorem sparse_sum_biUnion_le {α β : Type} [DecidableEq β] (f : β→ℝ) (h : ∀ r,0≤f r)
    (A : Finset α) (B : α→Finset β) : (∑ i∈A.biUnion B,f i)≤∑ a∈A,∑ i∈B a,f i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    exact (sparse_sum_union_le f h _ _).trans (add_le_add_left ih _)

def prattSparseTerminals (X q : ℕ) : ℕ→Finset ℕ
  | 0 => {q}
  | j+1 => (prattSparseSuccessorMultipliers X q).biUnion
      (fun m=>prattSparseTerminals X (m*q+1) j)

/-- Every actual bounded prime word reaches the recursively counted
terminal family, even when many different words have the same endpoint. -/
theorem pratt_sparse_terminal_mem_of_word (X q : ℕ) (w : List ℕ)
    (W : cutoffPrimeWord 2 q w) (hX : readPrimePath q w≤X) :
    readPrimePath q w∈prattSparseTerminals X q w.length := by
  induction w generalizing q with
  | nil => simp [readPrimePath,prattSparseTerminals]
  | cons m w ih =>
    have Q : q.Prime := by simpa [readPrimePath] using (W.2 0 (by simp)).2
    have P : (m*q+1).Prime := by simpa [readPrimePath] using (W.2 1 (by simp)).2
    have cut : m*q+1≤X := (pratt_read_prefix_monotone W (by simp : 1≤(m::w).length)).trans
      (by simpa using hX)
    have mX : m≤X := by
      have H := Nat.mul_le_mul_left m Q.one_lt.le
      rw [mul_one] at H
      omega
    have hm : m∈prattSparseSuccessorMultipliers X q :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨W.1 _ List.mem_cons_self,mX⟩,P,cut⟩
    have H : cutoffPrimeWord 2 (m*q+1) w := by
      simpa [readPrimePath] using cutoffPrimeWord_suffix W 1 (by simp)
    refine Finset.mem_biUnion.mpr ⟨m,hm,?_⟩
    exact ih _ H hX

/-- The reciprocal mass of actual reachable terminal primes has the
true log-log row cap raised to the actual path length. -/
theorem pratt_sparse_propagated_row_mass (X q j : ℕ) (hX : 2≤X) (hq : q.Prime) :
    (∑ p∈prattSparseTerminals X q j,1/(p:ℝ))≤
      (prattSparseUnweightedCap X)^j/(q:ℝ) := by
  let K := prattSparseUnweightedCap X
  have K0 : 0≤K := pratt_sparse_unweighted_cap_nonneg _
  induction j generalizing q with
  | zero => simp [prattSparseTerminals]
  | succ j ih =>
    have q0 : 0<(q:ℝ) := by exact_mod_cast hq.pos
    let M := prattSparseSuccessorMultipliers X q
    have E := sparse_sum_biUnion_le (fun p : ℕ=>1/(p:ℝ)) (fun p=>by positivity) M
      (fun m=>prattSparseTerminals X (m*q+1) j)
    have H : (∑ m∈M,1/((m*q+1:ℕ):ℝ))≤K/(q:ℝ) := by
      apply (le_div_iff₀ q0).mpr
      have e := pratt_sparse_unweighted_actual_row X q hX hq
      rw [mul_comm,Finset.mul_sum]
      simpa only [mul_one_div] using e
    rw [prattSparseTerminals]
    apply E.trans
    calc
      _≤∑ m∈M,K^j/((m*q+1:ℕ):ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        exact ih _ (Finset.mem_filter.mp hm).2.1
      _ = K^j*(∑ m∈M,1/((m*q+1:ℕ):ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun m _=> (mul_one_div _ _).symm)
      _ ≤ K^j*(K/(q:ℝ)) := mul_le_mul_of_nonneg_left H (pow_nonneg K0 _)
      _ = _ := by rw [pow_succ,mul_div_assoc]

theorem pratt_sparse_propagated_actual_seed_mass (X Y k j : ℕ)
    (hX : 2≤X) (hY : 2≤Y) (hk : 2≤k) :
    (∑ p∈(prattSparseBadPowerLabels X Y k).biUnion (fun q=>prattSparseTerminals X q j),1/(p:ℝ))≤
      (prattSparseUnweightedCap X)^j*
        ((1+Real.log (X:ℝ))*(2*(1/(Y:ℝ)^(k-1)))) := by
  have H := sparse_sum_biUnion_le (fun p : ℕ=>1/(p:ℝ)) (fun p=>by positivity)
    (prattSparseBadPowerLabels X Y k) (fun q=>prattSparseTerminals X q j)
  apply H.trans
  calc
    _≤∑ q∈prattSparseBadPowerLabels X Y k,(prattSparseUnweightedCap X)^j/(q:ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact pratt_sparse_propagated_row_mass X q j hX (Finset.mem_filter.mp hq).2.1
    _=(prattSparseUnweightedCap X)^j*(∑ q∈prattSparseBadPowerLabels X Y k,1/(q:ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun q _=> (mul_one_div _ _).symm)
    _≤_ := mul_le_mul_of_nonneg_left (pratt_sparse_bad_power_mass_at_scale X Y k (by omega) hY hk)
      (pow_nonneg (pratt_sparse_unweighted_cap_nonneg X) _)

#print axioms pratt_sparse_propagated_actual_seed_mass
end
end Pratt
