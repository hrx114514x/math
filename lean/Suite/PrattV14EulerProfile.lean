import Suite.PrattV14SieveActualDensity
import Mathlib.Data.Nat.Factorization.Basic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

abbrev cutoffPrimes (N : ℕ) := (Finset.range (N+1)).filter Nat.Prime

theorem harmonic_finset_log_lower (N : ℕ) :
    Real.log ((N+1:ℕ):ℝ) ≤ ∑ j∈Finset.range N, (((j+1:ℕ):ℝ))⁻¹ := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
    have hp : (0:ℝ)<((n+1+1:ℕ):ℝ) := by positivity
    have H := Real.log_le_sub_one_of_pos (div_pos hp hn)
    rw [Real.log_div hp.ne' hn.ne'] at H
    have Hrat : (((n+1+1:ℕ):ℝ)/((n+1:ℕ):ℝ))-1 = (((n+1:ℕ):ℝ))⁻¹ := by
      field_simp [hn.ne']
    rw [Hrat] at H
    push_cast at *
    linarith

/-- The factorization profile of each n≤N appears in this finite
    Euler-product box. All exponents fit in Fin (N+1). -/
def harmonicEulerProfile (N : ℕ) (n : Fin N) : ↥(cutoffPrimes N)→Fin (N+1) := fun p=>
  ⟨(n.val+1).factorization p.val,Nat.lt_succ_of_le (by
    have hp := (Finset.mem_filter.mp p.prop).2
    have hn : n.val+1≤N := n.isLt
    have hpow : N≤p.val^N := by
      have H : ∀ k : ℕ,k≤p.val^k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ]
          have hh := Nat.mul_le_mul_left (p.val^k) hp.two_le
          have hpos := pow_pos hp.pos k
          omega
      exact H N
    exact Nat.factorization_le_of_le_pow (hn.trans hpow))⟩

theorem harmonicEulerProfile_prod (N : ℕ) (n : Fin N) :
    (∏ p : ↥(cutoffPrimes N),p.val^((harmonicEulerProfile N n p).val))=n.val+1 := by
  classical
  change (∏ p : ↥(cutoffPrimes N),p.val^((n.val+1).factorization p.val)) = _
  rw [Finset.prod_coe_sort _ (fun p : ℕ => p^((n.val+1).factorization p))]
  have Hsub : (n.val+1).primeFactors ⊆ cutoffPrimes N := by
    intro p hp
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mem_primeFactors hp)).trans n.isLt)),
      Nat.prime_of_mem_primeFactors hp⟩
  rw [← Finset.prod_subset Hsub]
  · exact Nat.factorization_prod_pow_eq_self (Nat.succ_ne_zero _)
  · intro p _ hnp
    have H0 : (n.val+1).factorization p=0 :=
      Finsupp.not_mem_support_iff.mp (by simpa using hnp)
    simp [H0]

theorem harmonicEulerProfile_inj (N : ℕ) : Function.Injective (harmonicEulerProfile N) := by
  intro a b H
  have P := congrArg (fun f : ↥(cutoffPrimes N)→Fin (N+1) => ∏ p,p.val^(f p).val) H
  dsimp only at P
  rw [harmonicEulerProfile_prod,harmonicEulerProfile_prod] at P
  exact Fin.ext (by omega)

#print axioms harmonic_finset_log_lower
#print axioms harmonicEulerProfile_inj
end
end Pratt
