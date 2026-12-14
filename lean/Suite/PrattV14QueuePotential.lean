import Suite.Pratt
import Suite.PrattIterates
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000

def queuePotential (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * ((height p+1 : ℕ):ℝ) * Real.log p

theorem child_height_strict {p q : ℕ} (hq : q ∈ children p) : height q < height p := by
  have hP := child_lt hq
  have hQ := (child_prime hq).two_le
  have H := height_step (show 2 < p by omega)
  rw [H]
  exact Finset.le_sup (f := fun q => height q + 1) hq

theorem queueSolution_log_sum (n : ℕ) :
    (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p) = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

theorem queuePotential_nonneg (n : ℕ) : 0 ≤ queuePotential n := by
  apply Finset.sum_nonneg
  intro p hp
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.log_nonneg hp')

theorem queuePotential_initial (n h : ℕ) (hH : ∀ p ∈ n.primeFactors, height p+1 ≤ h) :
    queuePotential n ≤ (h:ℝ)*Real.log n := by
  unfold queuePotential
  rw [← queueSolution_log_sum n, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have H : ((height p+1 : ℕ):ℝ) ≤ h := by exact_mod_cast hH p hp
  have H₀ : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hlog := Real.log_nonneg H₀
  simpa only [mul_assoc,mul_comm (n.factorization p : ℝ) (h:ℝ), ← mul_assoc] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (show 0 ≤ (n.factorization p:ℝ) by positivity)) hlog

theorem queuePotential_children {p : ℕ} (hp : p.Prime) :
    queuePotential (p-1) + Real.log p ≤ ((height p+1 : ℕ):ℝ) * Real.log p := by
  have hp' : 2 ≤ p := hp.two_le
  have hcast : (0 : ℝ) < ((p-1 : ℕ):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have hcast' : ((p-1 : ℕ):ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  have hc : ∀ q ∈ (p-1).primeFactors, height q+1 ≤ height p := fun q hq => child_height_strict hq
  have hb := queuePotential_initial (p-1) (height p) hc
  have hl := Real.log_le_log hcast hcast'
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ (height p:ℝ) by positivity)
  push_cast
  linarith only [hb,hm]

theorem totient_primeFactors_subset {n : ℕ} (hn : n ≠ 0) :
    n.totient.primeFactors ⊆ n.primeFactors ∪ n.primeFactors.biUnion (fun p => (p-1).primeFactors) := by
  intro q hq
  rcases parent_of_totient_prime hn hq with H|⟨p,hp,hqp⟩
  · exact Finset.mem_union_left _ H
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,hqp⟩)

/-- At each exact Euler step the potential loses at least one log weight
    per currently present prime. No choice of occurrence scheduling required. -/
theorem queuePotential_step {n : ℕ} (hn : n ≠ 0) :
    queuePotential n.totient + (∑ p ∈ n.primeFactors, Real.log p) ≤ queuePotential n := by
  classical
  let S := n.primeFactors ∪ n.primeFactors.biUnion (fun p => (p-1).primeFactors)
  let W (p : ℕ) := ((height p+1 : ℕ):ℝ)*Real.log p
  have hm (m : ℕ) (hs : m.primeFactors ⊆ S) :
      queuePotential m = ∑ p ∈ S, (m.factorization p : ℝ)*W p := by
    unfold queuePotential
    simp_rw [mul_assoc]
    apply Finset.sum_subset hs
    intro p _ hp
    have h : m.factorization p = 0 := Finsupp.not_mem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [h]
  have hs : n.primeFactors ⊆ S := Finset.subset_union_left
  have hch (p : ℕ) (hp : p ∈ n.primeFactors) : (p-1).primeFactors ⊆ S := by
    intro q hq
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,hq⟩)
  have Hd (q : ℕ) : ((n.factorization q - 1 : ℕ):ℝ) =
      (n.factorization q : ℝ) - if q ∈ n.primeFactors then 1 else 0 := by
    by_cases H : q ∈ n.primeFactors
    · have ht : 0 < n.factorization q :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      rw [if_pos H,Nat.cast_sub (by omega)]
      norm_num
    · have ht : n.factorization q = 0 :=
        Finsupp.not_mem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [H,ht]
  have hE : queuePotential n.totient =
      queuePotential n - ∑ q ∈ n.primeFactors,W q + ∑ p ∈ n.primeFactors, queuePotential (p-1) := by
    rw [hm n.totient (totient_primeFactors_subset hn), hm n hs]
    simp_rw [factorization_totient_step hn,Nat.cast_add,Nat.cast_sum,Hd,add_mul,sub_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_mul]
    congr 1
    · congr 1
      simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
      have hF : S.filter (fun q => q ∈ n.primeFactors) = n.primeFactors := by
        ext q
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun h => ⟨hs h,h⟩⟩
      rw [hF]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p hp => (hm (p-1) (hch p hp)).symm
  rw [hE]
  have H := Finset.sum_le_sum (s:=n.primeFactors) (fun p hp =>
    queuePotential_children (Nat.prime_of_mem_primeFactors hp))
  rw [Finset.sum_add_distrib] at H
  change (∑ p ∈ n.primeFactors, queuePotential (p - 1)) + _ ≤ ∑ p ∈ n.primeFactors,W p at H
  linarith only [H]

#print axioms child_height_strict
#print axioms queuePotential_step
end
end Pratt
