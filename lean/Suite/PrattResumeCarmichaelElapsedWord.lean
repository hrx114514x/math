import Suite.PrattV14CarmichaelValuations
import Suite.PrattResumeCutoffWordExact

namespace Pratt
open scoped BigOperators

theorem carBlock_valuation_self_upper {p k : ℕ} (hp : p.Prime) :
    (carBlock p k).factorization p≤k-1 := by
  by_cases H : p=2 ∧ 3≤k
  · obtain ⟨rfl,hk⟩ := H
    rw [carBlock,if_pos ⟨rfl,hk⟩,hp.factorization_pow,Finsupp.single_eq_same]
    omega
  · have hsub : 0<p-1 := by have := hp.two_le; omega
    have hN : ¬p∣p-1 := by
      intro h
      have E := Nat.le_of_dvd hsub h
      have := hp.two_le
      omega
    rw [carBlock,if_neg H,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hsub.ne',
      Finsupp.add_apply,hp.factorization_pow,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hN,add_zero]

theorem carBlock_valuation_other_upper {p q k : ℕ} (hp : p.Prime) (hneq : q≠p) :
    (carBlock p k).factorization q≤(p-1).factorization q := by
  by_cases H : p=2 ∧ 3≤k
  · obtain ⟨rfl,hk⟩ := H
    rw [carBlock,if_pos ⟨rfl,hk⟩,hp.factorization_pow]
    simp [Finsupp.single_eq_of_ne hneq.symm]
  · have hsub : 0<p-1 := by have := hp.two_le; omega
    rw [carBlock,if_neg H,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hsub.ne',
      Finsupp.add_apply,hp.factorization_pow]
    simp [Finsupp.single_eq_of_ne hneq.symm]

/-- Every stay consumes one actual occurrence of the prime. A jump
charges the literal valuation on that edge, and the terminal charges
its original valuation in n. -/
def carElapsedWordBudget (n q : ℕ) : List ℕ→ℕ
  | [] => n.factorization q
  | m::w => (m*q).factorization q+carElapsedWordBudget n (m*q+1) w

/-- Actual valuation-max propagation, with arbitrary positive current
demand a. This handles 2 and repeated prime powers without replacing
Carmichael by the Euler iterate. -/
theorem car_iterate_valuation_elapsed_word (n k q a : ℕ) (hn : 0<n) (hq : q.Prime)
    (ha : 0<a) (H : a≤((groupCarmichael^[k]) n).factorization q) :
    ∃ w, cutoffPrimeWord 2 q w ∧ k+a≤carElapsedWordBudget n q w ∧ readPrimePath q w∣n := by
  classical
  induction k generalizing q a with
  | zero =>
    refine ⟨[],⟨by simp,?_⟩,by simpa [carElapsedWordBudget] using H,?_⟩
    · intro j hj
      simp [readPrimePath,hq,hq.two_le]
    · change q∣n
      by_contra h
      rw [show (groupCarmichael^[0]) n=n by rfl,Nat.factorization_eq_zero_of_not_dvd h] at H
      omega
  | succ k ih =>
    let N := (groupCarmichael^[k]) n
    rw [iterate_groupCarmichael_factorization hn] at H
    have ha' : (⊥:ℕ)<a := ha
    obtain ⟨r,hr,hR⟩ := (Finset.le_sup_iff (s:=N.primeFactors)
      (f:=fun r=>(carBlock r (N.factorization r)).factorization q) ha').mp H
    have hrP := Nat.prime_of_mem_primeFactors hr
    by_cases hneq : q=r
    · subst r
      have hU := hR.trans (carBlock_valuation_self_upper hq)
      have H' : a+1≤N.factorization q := by omega
      obtain ⟨w,hw,hE,hD⟩ := ih q (a+1) hq (by omega) H'
      exact ⟨w,hw,by omega,hD⟩
    · have HQ := hR.trans (carBlock_valuation_other_upper hrP hneq)
      have qD : q∣r-1 := by
        by_contra h
        rw [Nat.factorization_eq_zero_of_not_dvd h] at HQ
        omega
      obtain ⟨m,hm⟩ := qD
      have m0 : 0<m := by
        by_contra! E
        have := hrP.two_le
        have mZ : m=0 := by omega
        rw [mZ,mul_zero] at hm
        omega
      have e : m*q+1=r := by
        have := hrP.two_le
        rw [Nat.mul_comm,←hm]
        omega
      have H1 : 1≤N.factorization r := by
        have hS : r∈N.factorization.support := by rwa [Nat.support_factorization]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hS)
      obtain ⟨w,hw,hE,hD⟩ := ih r 1 hrP (by decide) H1
      refine ⟨m::w,⟨?_,?_⟩,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|H'
        · exact m0
        · exact hw.1 b H'
      · intro j hj
        cases j with
        | zero => simpa [readPrimePath] using And.intro hq.two_le hq
        | succ j =>
          have jj : j≤w.length := by simp only [List.length_cons] at hj; omega
          simpa only [List.take_succ_cons,readPrimePath,e] using hw.2 j jj
      · rw [carElapsedWordBudget,e,Nat.mul_comm,←hm]
        omega
      · simpa only [readPrimePath,e] using hD

/-- The elapsed-time upper bound in the sparse Carmichael manuscript,
as a word of literal prime labels. -/
theorem car_iterate_elapsed_word (n k q : ℕ) (hn : 0<n) (hq : q.Prime)
    (H : q∣(groupCarmichael^[k]) n) :
    ∃ w, cutoffPrimeWord 2 q w ∧ k≤carElapsedWordBudget n q w-1 ∧ readPrimePath q w∣n := by
  have v := hq.factorization_pos_of_dvd (groupCarmichael_iterate_pos hn k).ne' H
  obtain ⟨w,hw,hr,hd⟩ := car_iterate_valuation_elapsed_word n k q 1 hn hq (by decide) v
  exact ⟨w,hw,by omega,hd⟩

#print axioms car_iterate_valuation_elapsed_word
#print axioms car_iterate_elapsed_word
end Pratt
