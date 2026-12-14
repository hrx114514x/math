import Suite.PrattResumeIteratesSeedFixedBonferroni
import Suite.PrattResumeIteratesSeedExactCut

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 6500000

def prattSpreadAllPrimes (N : ℕ) : Finset ℕ := (Finset.Icc 2 (2*N)).filter Nat.Prime

theorem pratt_fixed_spread_word_weighted_succ (A : Finset ℕ) (θ : ℝ) (k N : ℕ)
    (S : Finset ℕ) (hS : S⊆prattSpreadAllPrimes N) (w : ℕ→ℝ) :
    (∑ p∈S,((prattFixedSpreadWords A θ (k+1) p).card:ℝ)*w p)=
      ∑ q∈prattSpreadAllPrimes N,((prattFixedSpreadWords A θ k q).card:ℝ)*
        (∑ p∈S,if q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ then w p else 0) := by
  let U := prattSpreadAllPrimes N
  let H (p q : ℕ) := q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ
  let C (q : ℕ) := ((prattFixedSpreadWords A θ k q).card:ℝ)
  calc
    _ = ∑ p∈S,∑ q∈U,if H p q then C q*w p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpI,hpP⟩ := Finset.mem_filter.mp (hS hp)
      rw [pratt_fixed_spread_word_count_succ A θ k p hpP,Nat.cast_sum,Finset.sum_mul,←Finset.sum_filter]
      have hEq : U.filter (H p)=(p-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(p:ℝ)^θ) := by
        ext q
        simp only [U,H,prattSpreadAllPrimes,Finset.mem_filter,Finset.mem_Icc]
        constructor
        · exact fun ⟨_,hq⟩=>hq
        · intro ⟨hq,hw⟩
          obtain ⟨hqP,hqD,hp0⟩ := Nat.mem_primeFactors.mp hq
          have hL := (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hqD).trans
            ((Nat.sub_le p 1).trans (Finset.mem_Icc.mp hpI).2)
          exact ⟨⟨⟨hqP.two_le,hL⟩,hqP⟩,hq,hw⟩
      rw [hEq]
    _ = ∑ q∈U,∑ p∈S,if H p q then C q*w p else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> simp [C]

/-- The fixed spread weighted-prefix iteration from exposed
unweighted prime-successor reciprocal rows. Acts on true path
multiplicities; no independence or proxy path counts. -/
theorem pratt_fixed_spread_prefix_bound_from_rows (A : Finset ℕ) (θ : ℝ) (k N : ℕ) (C : ℝ)
    (hC : 0≤C)
    (hRows : ∀ j<k, ∀ q∈prattSpreadAllPrimes N,
      (prattFixedSpreadWords A θ j q).Nonempty →
      (∑ p∈prattSpreadAllPrimes N,
        if q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ then 1/(p:ℝ) else 0)≤C/(q:ℝ)) :
    (∑ p∈prattSpreadAllPrimes N,((prattFixedSpreadWords A θ k p).card:ℝ)/(p:ℝ))≤
      C^k*(∑ q∈A,1/(q:ℝ)) := by
  let U := prattSpreadAllPrimes N
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    have H (p : ℕ) (hp : p∈U) :
        ((prattFixedSpreadWords A θ 0 p).card:ℝ)/(p:ℝ)=if p∈A then 1/(p:ℝ) else 0 := by
      have hpP : p.Prime := (Finset.mem_filter.mp hp).2
      by_cases hpA : p∈A <;> simp [prattFixedSpreadWords,hpP,hpA]
    change (∑ p∈U,((prattFixedSpreadWords A θ 0 p).card:ℝ)/(p:ℝ))≤_
    rw [show (∑ p∈U,((prattFixedSpreadWords A θ 0 p).card:ℝ)/(p:ℝ))=
      ∑ p∈U,if p∈A then 1/(p:ℝ) else 0 from Finset.sum_congr rfl H,←Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp=>(Finset.mem_filter.mp hp).2)
      (fun _ _ _=>by positivity)
  | succ k ih =>
    have hE : (∑ p∈U,((prattFixedSpreadWords A θ (k+1) p).card:ℝ)/(p:ℝ))=
      ∑ p∈U,((prattFixedSpreadWords A θ (k+1) p).card:ℝ)*(1/(p:ℝ)) := by simp only [mul_one_div]
    change (∑ p∈U,((prattFixedSpreadWords A θ (k+1) p).card:ℝ)/(p:ℝ))≤_
    rw [hE,pratt_fixed_spread_word_weighted_succ A θ k N U (Finset.Subset.rfl) (fun p=>1/(p:ℝ))]
    have hPoint (q : ℕ) (hq : q∈U) :
      ((prattFixedSpreadWords A θ k q).card:ℝ)*
        (∑ p∈U,if q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ then 1/(p:ℝ) else 0)≤
      ((prattFixedSpreadWords A θ k q).card:ℝ)*(C/(q:ℝ)) := by
      by_cases hQ : (prattFixedSpreadWords A θ k q).Nonempty
      · exact mul_le_mul_of_nonneg_left (hRows k (Nat.lt_succ_self _) q hq hQ) (by positivity)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hQ,Finset.card_empty]
        simp
    apply (Finset.sum_le_sum hPoint).trans
    rw [show (∑ q∈U,((prattFixedSpreadWords A θ k q).card:ℝ)*(C/(q:ℝ)))=
        C*(∑ q∈U,((prattFixedSpreadWords A θ k q).card:ℝ)/(q:ℝ)) by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring]
    exact (mul_le_mul_of_nonneg_left (ih (fun j hj=>hRows j (hj.trans (Nat.lt_succ_self _)))) hC).trans_eq (by rw [pow_succ]; ring)

#print axioms pratt_fixed_spread_word_weighted_succ
#print axioms pratt_fixed_spread_prefix_bound_from_rows
def prattFixedSpreadCross (A : Finset ℕ) (θ : ℝ) (k p : ℕ) : ℝ :=
  let B := (p-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(p:ℝ)^θ)
  let w : ℕ→ℝ := fun q=>((prattFixedSpreadWords A θ k q).card:ℝ)
  ∑ q∈B,∑ r∈B,if q=r then (0:ℝ) else w q*w r

def prattFixedSpreadLift (N : ℕ) (θ : ℝ) (w : ℕ→ℝ) (q : ℕ) : ℝ :=
  ∑ p∈prattSpreadAllPrimes N,if q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ then w p else 0

/-- Actual companion ordered-pair ledger under one link: either
the first children already differ (actual cross term), or one
common child continues with its ordered pair. This is the exact
finite transfer allowing the two sieve branches at every level. -/
theorem pratt_fixed_spread_pair_weighted_succ (A : Finset ℕ) (θ : ℝ) (k N : ℕ)
    (w : ℕ→ℝ) :
    (∑ p∈prattSpreadAllPrimes N,(((prattFixedSpreadWords A θ (k+1) p).offDiag.card):ℝ)*w p)=
      (∑ q∈prattSpreadAllPrimes N,(((prattFixedSpreadWords A θ k q).offDiag.card):ℝ)*
        prattFixedSpreadLift N θ w q)+
      ∑ p∈prattSpreadAllPrimes N,prattFixedSpreadCross A θ k p*w p := by
  let U := prattSpreadAllPrimes N
  let H (p q : ℕ) := q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ
  let C (q : ℕ) := (((prattFixedSpreadWords A θ k q).offDiag.card):ℝ)
  calc
    _ = ∑ p∈U,((∑ q∈U,if H p q then C q else 0)+prattFixedSpreadCross A θ k p)*w p := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpI,hpP⟩ := Finset.mem_filter.mp hp
      rw [pratt_fixed_spread_top_ordered_pairs_split A θ k p hpP,←Finset.sum_filter]
      change ((∑ q∈(p-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(p:ℝ)^θ),C q)+
        prattFixedSpreadCross A θ k p)*w p=_
      have hEq : U.filter (H p)=(p-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(p:ℝ)^θ) := by
        ext q
        simp only [U,H,prattSpreadAllPrimes,Finset.mem_filter,Finset.mem_Icc]
        constructor
        · exact fun ⟨_,hq⟩=>hq
        · intro ⟨hq,hw⟩
          obtain ⟨hqP,hqD,hp0⟩ := Nat.mem_primeFactors.mp hq
          have hL := (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hqD).trans
            ((Nat.sub_le p 1).trans (Finset.mem_Icc.mp hpI).2)
          exact ⟨⟨⟨hqP.two_le,hL⟩,hqP⟩,hq,hw⟩
      rw [hEq]
    _ = (∑ p∈U,∑ q∈U,if H p q then C q*w p else 0) +
      ∑ p∈U,prattFixedSpreadCross A θ k p*w p := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      rw [add_mul,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      split_ifs <;> simp
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q hq
      unfold prattFixedSpreadLift
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> simp [C]

/-- Unroll the exact first-separation ledger over all possible
levels, using the genuine lifted suffix weight at each step.
No bound on the numerical magnitude of different-root collisions
is assumed or asserted by this finite identity. -/
theorem pratt_fixed_spread_pair_ledger (A : Finset ℕ) (θ : ℝ) (N k : ℕ) (w : ℕ→ℝ) :
    (∑ p∈prattSpreadAllPrimes N,(((prattFixedSpreadWords A θ k p).offDiag.card):ℝ)*w p)=
      ∑ j∈Finset.range k,∑ p∈prattSpreadAllPrimes N,prattFixedSpreadCross A θ j p*
        ((prattFixedSpreadLift N θ)^[k-1-j] w) p := by
  induction k generalizing w with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro p hp
    rw [prattFixedSpreadWords]
    split_ifs <;> simp [Finset.offDiag_card]
  | succ k ih =>
    rw [pratt_fixed_spread_pair_weighted_succ,ih,Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hJ := Finset.mem_range.mp hj
      have hEq : k+1-1-j=(k-1-j)+1 := by omega
      rw [hEq,Function.iterate_succ_apply]
    · rw [show k+1-1-k=0 by omega,Function.iterate_zero_apply]

#print axioms pratt_fixed_spread_pair_weighted_succ
#print axioms pratt_fixed_spread_pair_ledger

end
end Pratt
