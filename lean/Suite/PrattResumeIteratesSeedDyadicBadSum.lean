import Suite.PrattResumeHarmonicBudget

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Summing the source unsuccessful-prime dyadic count over the
actual labels costs only a bounded reciprocal mass. The lower band
endpoint need not be used in this summation. -/
theorem pratt_seed_dyadic_bad_reciprocal (B : Finset ℕ) (b : ℕ) (T C : ℝ)
    (hT : 0<T) (hC : 0≤C) (hb : 0<b)
    (hB : ∀ p∈B,3≤p ∧ p≤2^(b+1))
    (hBad : ∀ i∈Finset.Icc 1 b,
      (((B.filter (fun p=>2^i<p∧p≤2*2^i)).card):ℝ)≤
        C*((2^i:ℕ):ℝ)/(T*Real.log ((2^i:ℕ):ℝ))) :
    (∑ p∈B,1/(p:ℝ))≤C*(1+Real.log (b:ℝ))/(T*Real.log 2) := by
  classical
  let J := Finset.Icc 1 b
  let f (p : ℕ) := (p-1).log2
  let l := Real.log 2
  have hl : 0<l := Real.log_pos (by norm_num)
  have hDy (p : ℕ) (hp : p∈B) : f p∈J ∧ 2^(f p)<p ∧ p≤2*2^(f p) := by
    obtain ⟨hp3,hpB⟩ := hB p hp
    have hp0 : p-1≠0 := by omega
    have hL : 1≤f p := by
      apply (Nat.le_log2 hp0).mpr
      norm_num
      omega
    have hU : f p≤b := by
      have HH : p-1<2^(b+1) := by omega
      exact Nat.lt_succ_iff.mp ((Nat.log2_lt hp0).mpr HH)
    have H := Nat.log2_self_le hp0
    have H' : p-1<2^((p-1).log2+1) := Nat.lt_log2_self
    rw [pow_succ,mul_comm] at H'
    exact ⟨Finset.mem_Icc.mpr ⟨hL,hU⟩,by unfold f; omega,by unfold f; omega⟩
  have hOne (i : ℕ) (hi : i∈J) :
      (∑ p∈B.filter (fun p=>f p=i),1/(p:ℝ))≤(C/(T*l))*(1/(i:ℝ)) := by
    let A := B.filter (fun p=>2^i<p∧p≤2*2^i)
    have hSub : B.filter (fun p=>f p=i)⊆A := by
      intro p hp
      obtain ⟨hpB,hEq⟩ := Finset.mem_filter.mp hp
      have H := (hDy p hpB).2
      rw [hEq] at H
      exact Finset.mem_filter.mpr ⟨hpB,H⟩
    have hA : (∑ p∈A,1/(p:ℝ))≤(A.card:ℝ)*(1/((2^i:ℕ):ℝ)) := by
      rw [←nsmul_eq_mul,←Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      have H := (Finset.mem_filter.mp hp).2.1.le
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast H)
    have hLog : Real.log ((2^i:ℕ):ℝ)=(i:ℝ)*l := by rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    calc
      _ ≤ ∑ p∈A,1/(p:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>by positivity)
      _ ≤ _ := hA
      _ ≤ (C*((2^i:ℕ):ℝ)/(T*Real.log ((2^i:ℕ):ℝ)))*(1/((2^i:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_right (hBad i hi) (by positivity)
      _ = _ := by
        have hi0 : (0:ℝ) < (i:ℝ) := by
          exact_mod_cast (show (0:ℕ) < i from (Nat.succ_pos 0).trans_le (Finset.mem_Icc.mp hi).1)
        rw [hLog]
        field_simp [hl.ne',hT.ne',hi0.ne',show (((2:ℕ)^i:ℕ):ℝ)≠0 by positivity]
        <;> ring
  calc
    _ = ∑ i∈J,∑ p∈B.filter (fun p=>f p=i),1/(p:ℝ) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun p hp=>(hDy p hp).1) _
    _ ≤ ∑ i∈J,(C/(T*l))*(1/(i:ℝ)) := Finset.sum_le_sum hOne
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (pratt_harmonic_upper b hb) (by positivity)).trans_eq (by ring)

#print axioms pratt_seed_dyadic_bad_reciprocal
end
end Pratt

