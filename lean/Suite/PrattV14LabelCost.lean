import Suite.Pratt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Word-independent weighted statistic on genuine Pratt trees. -/
def labelCost (g : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p ≤ 2 then g p else g p + (children p).attach.sum (fun q => labelCost g q.val)
termination_by p
decreasing_by exact child_lt q.2

theorem labelCost_step (g : ℕ → ℝ) {p : ℕ} (hp : 2 < p) :
    labelCost g p = g p + ∑ q ∈ children p, labelCost g q := by
  rw [labelCost,if_neg (not_le.mpr hp),Finset.sum_attach]

theorem labelCost_abs_le_vertices (g : ℕ → ℝ) (p : ℕ) (hp : p.Prime)
    (hg : ∀ q, q.Prime → |g q| ≤ 1) :
    |labelCost g p| ≤ vertices p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
      by_cases H : p ≤ 2
      · rw [labelCost,if_pos H,vertices,if_pos H]
        simpa using hg p hp
      · rw [labelCost_step g (not_le.mp H),vertices_step (not_le.mp H),Nat.cast_add,Nat.cast_sum,Nat.cast_one]
        calc
          _ ≤ |g p| + |∑ q ∈ children p,labelCost g q| := abs_add_le _ _
          _ ≤ 1 + ∑ q ∈ children p, |labelCost g q| :=
            add_le_add (hg p hp) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ _ := add_le_add_left
            (Finset.sum_le_sum (fun q hq => ih q (child_lt hq) (child_prime hq))) _

theorem labelCost_abs_log_bound (g : ℕ → ℝ) (p : ℕ) (hp : p.Prime)
    (hg : ∀ q, q.Prime → |g q| ≤ 1) :
    |labelCost g p| ≤ (2/Real.log 2)*Real.log p := by
  have H := labelCost_abs_le_vertices g p hp hg
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2:ℝ)^(leaves p) ≤ p := by exact_mod_cast (pow_leaves_le p hp)
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^(leaves p)) hpow
  rw [Real.log_pow] at hlog
  have hV : (vertices p : ℝ) ≤ 2 * (leaves p : ℝ) := by
    by_cases h2 : p=2
    · subst p; rw [vertices_two,leaf_two]; norm_num
    · rw [vertices_eq_twice_leaves p hp (by have := hp.two_le;omega),Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ (vertices p : ℝ) := H
    _ ≤ _ := hV
    _ ≤ 2*(Real.log p/Real.log 2) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ h₂).mpr hlog) (by norm_num)
    _ = _ := by ring

def depthCost (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, p => g p
  | d+1, p => ∑ q ∈ children p, depthCost g d q

theorem children_log_sum_le {p : ℕ} (hp : p.Prime) :
    ∑ q ∈ children p, Real.log q ≤ Real.log p := by
  have hz (q : ℕ) (hq : q ∈ children p) : (q:ℝ) ≠ 0 := by
    exact_mod_cast (child_prime hq).ne_zero
  rw [← Real.log_prod _ _ hz,← Nat.cast_prod]
  have hI := (child_product_le hp).trans (Nat.sub_le _ _)
  have hpos : 0 < (∏ q ∈ children p,q:ℕ) :=
    Finset.prod_pos (fun q hq => (child_prime hq).pos)
  exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hI)

/-- Each entire fixed depth in the Pratt tree retains at most the
    root's logarithmic mass. Multiplicities across branches are kept. -/
theorem depth_log_mass_le (d p : ℕ) (hp : p.Prime) :
    depthCost (fun q => Real.log q) d p ≤ Real.log p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
      change (∑ q ∈ children p,depthCost (fun q => Real.log q) d q) ≤ _
      exact (Finset.sum_le_sum (fun q hq => ih q (child_prime hq))).trans (children_log_sum_le hp)

/-- Exact deterministic bound for the number of labels above exp(Z) at
    any integer depth, needed ahead of the exceptional-set argument. -/
theorem depth_large_count_times_le_log (d p : ℕ) (hp : p.Prime) (Z : ℝ) :
    Z * depthCost (fun q => if Z ≤ Real.log q then 1 else 0) d p ≤ Real.log p := by
  have aux (d p : ℕ) (hp : p.Prime) :
      Z * depthCost (fun q => if Z ≤ Real.log q then 1 else 0) d p ≤
        depthCost (fun q => Real.log q) d p := by
    induction d generalizing p with
    | zero =>
        simp only [depthCost]
        split
        · rename_i H; simpa using H
        · simp only [mul_zero]
          exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    | succ d ih =>
        simp only [depthCost,Finset.mul_sum]
        exact Finset.sum_le_sum (fun q hq => ih q (child_prime hq))
  exact (aux d p hp).trans (depth_log_mass_le d p hp)

#print axioms labelCost_abs_log_bound
#print axioms depth_log_mass_le
#print axioms depth_large_count_times_le_log
end
end Pratt
