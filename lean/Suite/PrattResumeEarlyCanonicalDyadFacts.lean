import Suite.PrattResumeEarlySparseGate

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section

theorem pratt_early_canonical_dyad_bounds (q : ℕ) (hq : 2≤q) :
    0<prattEarlyCanonicalDyad q ∧ prattEarlyCanonicalDyad q<q ∧
      q≤2*prattEarlyCanonicalDyad q := by
  unfold prattEarlyCanonicalDyad
  have h₁ := Nat.log2_self_le (by omega : q-1≠0)
  have h₂ : q-1<2^((q-1).log2+1) := Nat.lt_log2_self
  rw [pow_succ,mul_comm] at h₂
  refine ⟨by positivity,by omega,by omega⟩

theorem pratt_early_canonical_dyad_index (i q : ℕ) (hL : 2^i<q) (hU : q≤2*(2^i)) :
    prattEarlyCanonicalDyad q=2^i := by
  have hQ : q-1≠0 := by
    have : 0<(2:ℕ)^i := by positivity
    omega
  have ha : i≤(q-1).log2 := (Nat.le_log2 hQ).mpr (by omega)
  have hb : (q-1).log2 < i + 1 := by
    apply (Nat.log2_lt hQ).mpr
    rw [pow_succ,mul_comm]
    omega
  unfold prattEarlyCanonicalDyad
  congr 1
  omega

def prattEarlyDyadLog (i : ℕ) : ℝ := Real.log (Nat.cast ((2:ℕ)^i))

theorem pratt_early_log_power_dyad (i : ℕ) :
    prattEarlyDyadLog i=(i:ℝ)*Real.log 2 := by
  simp [prattEarlyDyadLog,Real.log_pow]

theorem pratt_early_canonical_dyad_tendsto :
    Tendsto prattEarlyCanonicalDyad atTop atTop := by
  refine tendsto_atTop.2 (fun b=>?_ )
  filter_upwards [eventually_ge_atTop (2*b+2)] with q hq
  have H := (pratt_early_canonical_dyad_bounds q (by omega)).2.2
  omega

#print axioms pratt_early_canonical_dyad_bounds
#print axioms pratt_early_canonical_dyad_index
end
end Pratt
