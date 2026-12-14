import Suite.PrattV14SieveSupport

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem geometric_sieve_band_budget (C : ℝ) (N : ℕ) :
    (∑ j∈Finset.range N,(C+(j:ℝ))/(2:ℝ)^j) =
      2*(C+1)-2*(C+(N:ℝ)+1)/(2:ℝ)^N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    push_cast
    have H : (2:ℝ)^n ≠ 0 := by positivity
    field_simp [H] <;> ring

/-- For the actual geometric bands, the source even cutoff 2(C+j)
    gives upper denominator support log s≤4(C+1)log z. -/
theorem upperSieve_geometric_support (N C : ℕ) (z : ℝ) (hz : 1≤z)
    (B : Fin N→Finset ℕ) (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hlog : ∀ i p,p∈B i→Real.log p≤Real.log z/(2:ℝ)^i.val)
    (u : UpperSieveChoices B (fun i=>C+i.val)) :
    Real.log (upperSieveDenominator u:ℕ)≤4*((C:ℝ)+1)*Real.log z := by
  have hZ := Real.log_nonneg hz
  apply (upperSieveDenominator_log_support hP hB (fun i=>Real.log z/(2:ℝ)^i.val)
    (fun i=>by positivity) hlog u).trans
  have he :
      (∑ i : Fin N, 2*(((C+i.val:ℕ):ℝ))*(Real.log z/(2:ℝ)^i.val)) =
      (2*Real.log z) * ∑ j∈Finset.range N,((C:ℝ)+(j:ℝ))/(2:ℝ)^j := by
    rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [he,geometric_sieve_band_budget]
  calc
    _ ≤ (2*Real.log z)*(2*((C:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = _ := by ring

#print axioms geometric_sieve_band_budget
#print axioms upperSieve_geometric_support
end
end Pratt
