import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Arithmetic core of the Pratt-tree drafts in supplements/pratt.
The tree branches to distinct prime divisors of the parent minus one.
Each vertex occurrence counts separately, and the edge-height is zero at 2. -/
namespace Pratt
open scoped BigOperators

def children (p : ℕ) : Finset ℕ := (p - 1).primeFactors

theorem child_lt {p q : ℕ} (hq : q ∈ children p) : q < p := by
  have h := Nat.le_of_mem_primeFactors hq
  have h' := (Nat.prime_of_mem_primeFactors hq).two_le
  change q ≤ p - 1 at h
  omega

theorem child_prime {p q : ℕ} (hq : q ∈ children p) : q.Prime :=
  Nat.prime_of_mem_primeFactors hq

/-- An odd prime child satisfies 2q+1 ≤ p since q and 2 divide p−1. -/
theorem child_doubles {p q : ℕ} (hp : p.Prime) (hq : q ∈ children p) (hne : q ≠ 2) :
    2 * q + 1 ≤ p := by
  have htwo : 2 ∣ p - 1 := by
    have hodd := hp.odd_of_ne_two (by have := child_lt hq; have := (child_prime hq).two_le; omega)
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hcop : Nat.Coprime 2 q :=
    (Nat.coprime_primes Nat.prime_two (child_prime hq)).mpr hne.symm
  have hdiv : 2 * q ∣ p - 1 :=
    hcop.mul_dvd_of_dvd_of_dvd htwo (Nat.dvd_of_mem_primeFactors hq)
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by have := hp.two_le; omega) hdiv) (by have := hp.two_le; omega))

/-- Multiplicative form of the loss of log weight down to the next level. -/
theorem child_product_le {p : ℕ} (hp : p.Prime) :
    (∏ q ∈ children p, q) ≤ p - 1 :=
  Nat.le_of_dvd (by have := hp.two_le; omega) (Nat.prod_primeFactors_dvd _)

def leaves (p : ℕ) : ℕ :=
  if p ≤ 2 then 1 else
    (children p).attach.sum (fun q => leaves q.1)
termination_by p
decreasing_by exact child_lt q.2

def vertices (p : ℕ) : ℕ :=
  if p ≤ 2 then 1 else
    1 + (children p).attach.sum (fun q => vertices q.1)
termination_by p
decreasing_by exact child_lt q.2

def height (p : ℕ) : ℕ :=
  if p ≤ 2 then 0 else
    (children p).attach.sup (fun q => height q.1 + 1)
termination_by p
decreasing_by exact child_lt q.2

theorem leaves_step {p : ℕ} (hp : 2 < p) : leaves p = ∑ q ∈ children p, leaves q := by
  rw [leaves, if_neg (not_le.mpr hp), Finset.sum_attach]

theorem vertices_step {p : ℕ} (hp : 2 < p) :
    vertices p = 1 + ∑ q ∈ children p, vertices q := by
  rw [vertices, if_neg (not_le.mpr hp), Finset.sum_attach]

theorem height_step {p : ℕ} (hp : 2 < p) :
    height p = (children p).sup (fun q => height q + 1) := by
  rw [height, if_neg (not_le.mpr hp)]
  exact Finset.sup_attach _ (fun q => height q + 1)

theorem two_child {p : ℕ} (hp : p.Prime) (h : 2 < p) : 2 ∈ children p := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  change 2 ∈ (p - 1).primeFactors
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨k, by omega⟩, by omega⟩

theorem leaf_two : leaves 2 = 1 := by rw [leaves]; norm_num
theorem vertices_two : vertices 2 = 1 := by rw [vertices]; norm_num
theorem height_two : height 2 = 0 := by rw [height]; norm_num

/-- Every prime root above 2 has exactly as many internal vertices as leaves. -/
theorem vertices_eq_twice_leaves (p : ℕ) (hp : p.Prime) (h : 2 < p) :
    vertices p = 2 * leaves p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have h2 := two_child hp h
    rw [vertices_step h, leaves_step h, ← Finset.sum_erase_add _ _ h2,
      ← Finset.sum_erase_add _ _ h2, vertices_two, leaf_two]
    have hh : (∑ q ∈ (children p).erase 2, vertices q) =
        ∑ q ∈ (children p).erase 2, 2 * leaves q := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hq
      exact ih q (child_lt hm) (child_prime hm) (by have := (child_prime hm).two_le; omega)
    rw [hh, ← Finset.mul_sum]
    omega

/-- Exact integer form of the leaf-label log budget. -/
theorem pow_leaves_le (p : ℕ) (hp : p.Prime) : 2 ^ leaves p ≤ p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hh : p = 2
    · subst p
      simp [leaf_two]
    · have h : 2 < p := by have := hp.two_le; omega
      rw [leaves_step h, ← Finset.prod_pow_eq_pow_sum]
      exact (Finset.prod_le_prod
        (fun q _ => Nat.zero_le _)
        (fun q hq => ih q (child_lt hq) (child_prime hq))).trans
        ((child_product_le hp).trans (Nat.sub_le _ _))

theorem vertices_log_bound (p : ℕ) (hp : p.Prime) :
    vertices p ≤ 2 * Nat.log 2 p := by
  have hh : leaves p ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (pow_leaves_le p hp)
  by_cases h : p = 2
  · subst p
    rw [vertices_two, leaf_two] at *
    omega
  · rw [vertices_eq_twice_leaves p hp (by have := hp.two_le; omega)]
    omega

/-- Unconditional pointwise height bound from the source's path-doubling argument.
It is deliberately a coarse logarithmic bound, not a density-one estimate. -/
theorem pow_height_lt (p : ℕ) (hp : p.Prime) : 2 ^ height p < p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp2 : p = 2
    · subst p
      simp [height_two]
    · have h : 2 < p := by have := hp.two_le; omega
      have hpos (q : ℕ) (hq : q ∈ children p) : 2 ^ (height q + 1) ≤ p - 1 := by
        by_cases hq2 : q = 2
        · subst q
          rw [height_two]
          omega
        · have hx := ih q (child_lt hq) (child_prime hq)
          have hy := child_doubles hp hq hq2
          rw [pow_succ]
          omega
      have hex : ∃ q ∈ children p, height p = height q + 1 := by
        have hn : (children p).Nonempty := ⟨2, two_child hp h⟩
        rw [height_step h]
        exact Finset.exists_mem_eq_sup (children p) hn _
      obtain ⟨q,hq,heq⟩ := hex
      rw [heq]
      exact (hpos q hq).trans_lt (by omega)

theorem height_le_log (p : ℕ) (hp : p.Prime) : height p ≤ Nat.log 2 p :=
  Nat.le_log_of_pow_le (by decide) (pow_height_lt p hp).le

/-- Exhaustive finite statistics from the same definitions, not from the bundled logs. -/
def finiteStats (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((List.range (n + 1)).filter Nat.Prime).foldl
    (fun (np,nv,mh,mv) p => (np+1,nv+vertices p,max mh (height p),max mv (vertices p)))
    (0,0,0,0)

theorem finite_stats_100000 : finiteStats 100000 = (9592,139265,9,24) := by
  native_decide

#print axioms vertices_eq_twice_leaves
#print axioms vertices_log_bound
#print axioms pow_height_lt
#print axioms finite_stats_100000
end Pratt
