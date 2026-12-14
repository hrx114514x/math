import Suite.PrattResumeAttachHugeWord
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Pratt
open scoped BigOperators
noncomputable section

private theorem log_succ_sub_ge_inv_succ (n : ℕ) (hn : 0<n) :
    (1:ℝ)/(n+1)≤Real.log ((n:ℝ)+1)-Real.log (n:ℝ) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have H := Real.log_le_sub_one_of_pos (show 0<(n:ℝ)/(n+1) by positivity)
  rw [Real.log_div hp.ne' (by positivity : (n:ℝ)+1≠0)] at H
  have E : (n:ℝ)/(n+1)-1 = -(1/(n+1):ℝ) := by field_simp
  linarith only [H,E]

theorem pratt_natural_harmonic_le_log (n : ℕ) :
    (∑ i∈Finset.range n, (1:ℝ)/(i+1))≤1+Real.log (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hn : n=0
    · subst n
      simp
    · have H := log_succ_sub_ge_inv_succ n (Nat.pos_of_ne_zero hn)
      push_cast
      linarith only [H,ih]

/-- Elementary literal harmonic bound for any finite set of allowed
    continuations, with the exact weight τ/h. -/
theorem pratt_harmonic_multipliers_le_log (H : Finset ℕ) (D : ℕ) (τ : ℝ) (hτ : 0≤τ)
    (hH : ∀ m∈H,0<m ∧ m≤D) :
    (∑ m∈H,τ/(m:ℝ))≤τ*(1+Real.log (D:ℝ)) := by
  classical
  let A := (Finset.range D).image (fun i:ℕ=>i+1)
  have hh : H⊆A := by
    intro m hm
    obtain ⟨h1,hD⟩ := hH m hm
    exact Finset.mem_image.mpr ⟨m-1,Finset.mem_range.mpr (by omega),by omega⟩
  calc
    _ ≤ ∑ m∈A,τ/(m:ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hh
      (fun m _ _=>div_nonneg hτ (by positivity))
    _ = τ*(∑ i∈Finset.range D,(1:ℝ)/(i+1)) := by
      unfold A
      rw [Finset.sum_image (fun a _ b _ HAB=>by omega),Finset.mul_sum]
      simp only [Nat.cast_add,Nat.cast_one, mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pratt_natural_harmonic_le_log D) hτ

#print axioms pratt_harmonic_multipliers_le_log
end
end Pratt
