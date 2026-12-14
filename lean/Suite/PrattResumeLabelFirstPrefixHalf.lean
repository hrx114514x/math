import Suite.PrattResumeLabelFirstModelExtend
import Mathlib.Data.Nat.Factorization.Basic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelFirstPrefix (N : ℕ) (f : ℕ→ℝ) : ℝ :=
  ∑ p∈(Finset.Icc 1 N).filter Nat.Prime,
    ∑ q∈((p-1).divisors.filter Nat.Prime),f q

def prattLabelFirstDyad (X : ℕ) (f : ℕ→ℝ) : ℝ :=
  ∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
    ∑ q∈((p-1).divisors.filter Nat.Prime),f q

theorem pratt_label_child_at_prime_log_bound (p : ℕ) (hp : p.Prime)
    (f : ℕ→ℝ) (hf : ∀ q,q.Prime → |f q|≤Real.log (q:ℝ)) :
    |∑ q∈((p-1).divisors.filter Nat.Prime),f q|≤Real.log (p:ℝ) := by
  let n := p-1
  have hn : 0<n := by have H := hp.two_le; dsimp [n]; omega
  have EQ : n.divisors.filter Nat.Prime=n.primeFactors := by
    ext q
    simp only [Finset.mem_filter,Nat.mem_divisors,Nat.mem_primeFactors,hn.ne',and_true,and_comm]
  change |∑ q∈n.divisors.filter Nat.Prime,f q|≤_
  rw [EQ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun q hq=>hf q (Nat.prime_of_mem_primeFactors hq))).trans ?_)
  rw [←Real.log_prod _ _ (fun q hq=>by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  have hN : 0<∏ q∈n.primeFactors,q :=
    Finset.prod_pos (fun q hq=>(Nat.prime_of_mem_primeFactors hq).pos)
  have hN' : (∏ q∈n.primeFactors,q)≤p := (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)).trans
    (Nat.sub_le _ _)
  rw [←Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast hN
  · exact_mod_cast hN'

theorem pratt_label_first_prefix_half_step (N : ℕ) (hN : 1<N) (f : ℕ→ℝ)
    (hf : ∀ q,q.Prime → |f q|≤Real.log (q:ℝ)) :
    |prattLabelFirstPrefix N f-prattLabelFirstPrefix (N/2) f-prattLabelFirstDyad (N/2) f|≤
      Real.log (N:ℝ) := by
  let X := N/2
  let P (A : ℕ) := (Finset.Icc 1 A).filter Nat.Prime
  let D := (Finset.Icc (X+1) (2*X)).filter Nat.Prime
  let F (p : ℕ) := ∑ q∈((p-1).divisors.filter Nat.Prime),f q
  have hX : 2*X≤N := by
    dsimp [X]
    have H := Nat.div_mul_le_self N 2
    omega
  have hX' : N≤2*X+1 := by
    dsimp [X]
    have H := Nat.mod_add_div N 2
    have HH := Nat.mod_lt N (by decide : 0<2)
    omega
  have hsub (a b : ℕ) (h : a≤b) : P a⊆P b := by
    intro p hp
    simp only [P,Finset.mem_filter,Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1,hp.1.2.trans h⟩,hp.2⟩
  have hSD : P (2*X)\P X=D := by
    ext p
    by_cases hp : p.Prime <;> simp only [P,D,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc,hp,and_true,and_false,not_false_eq_true] <;> omega
  have hSO : P N\P (2*X)⊆{N} := by
    intro p hp
    have hP := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    simp only [P,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc,Finset.mem_singleton,hP,and_true] at hp ⊢
    omega
  have HB := Finset.sum_sdiff (f:=F) (hsub X (2*X) (by omega))
  rw [hSD] at HB
  have HA := Finset.sum_sdiff (f:=F) (hsub (2*X) N hX)
  have HS : prattLabelFirstPrefix N f-prattLabelFirstPrefix X f-prattLabelFirstDyad X f=
      ∑ p∈P N\P (2*X),F p := by
    change (∑ p∈P N,F p)-(∑ p∈P X,F p)-(∑ p∈D,F p)=_
    linarith only [HA,HB]
  rw [HS]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g:=fun _=>Real.log (N:ℝ)) (fun p hp=>?_)).trans ?_)
  · have hp' := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
    exact (pratt_label_child_at_prime_log_bound p hp'.2 f hf).trans
      (Real.log_le_log (by exact_mod_cast hp'.2.pos)
        (by exact_mod_cast (Finset.mem_Icc.mp hp'.1).2))
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hSO (fun _ _ _=>Real.log_nonneg
      (by exact_mod_cast (show 1≤N by omega)))).trans_eq (by simp)

#print axioms pratt_label_first_prefix_half_step
end
end Pratt
