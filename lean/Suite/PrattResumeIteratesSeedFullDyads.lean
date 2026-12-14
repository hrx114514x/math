import Suite.PrattResumePrimeDyadElementaryLower
import Suite.PrattResumeIteratesOrderedProgressionStripe

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section

private theorem seed_harmonic_interval_lower (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    Real.log (b:ℝ)-Real.log (a:ℝ) ≤ ∑ i ∈ Finset.Ico a b, 1/(i:ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n han ih =>
    have hn : (0:ℝ) < n := by exact_mod_cast (ha.trans_le han)
    have he : Real.log ((n:ℝ)+1)-Real.log (n:ℝ)≤1/(n:ℝ) := by
      rw [←Real.log_div (by positivity : (n:ℝ)+1≠0) hn.ne']
      have h := Real.log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/(n:ℝ) by positivity)
      convert h using 1
      field_simp [hn.ne']
      <;> ring
    rw [Finset.sum_Ico_succ_top han, Nat.cast_succ]
    linarith only [ih,he]

/-- Actual integer full dyads in the original lower q-band. Assuming
the literal preceding-depth dyad-count lower bound on the capped branch,
the required reciprocal mass follows by a deterministic finite sum. -/
theorem pratt_seed_successful_full_dyads_reciprocal
    (a b : ℕ) (G : Finset ℕ) (c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c)
    (hD : ∀ i ∈ Finset.Ico a b,
      c*((2^i:ℕ):ℝ)/Real.log ((2^i:ℕ):ℝ) ≤
      ((G.filter (fun q => 2^i<q ∧ q≤2^(i+1))).card:ℝ)) :
    c*(Real.log (b:ℝ)-Real.log (a:ℝ))/(2*Real.log 2) ≤ ∑ q∈G,1/(q:ℝ) := by
  let A (i : ℕ) := G.filter (fun q => 2^i<q ∧ q≤2^(i+1))
  let I := Finset.Ico a b
  let F := I.biUnion A
  have hFG : F⊆G := by
    intro q hq
    obtain ⟨i,hi,hq'⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hq').1
  have hDisj : (I : Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro q hqi hqj
    obtain ⟨hqi1,hqi2⟩ := (Finset.mem_filter.mp hqi).2
    obtain ⟨hqj1,hqj2⟩ := (Finset.mem_filter.mp hqj).2
    rcases lt_or_gt_of_ne hij with h | h
    · have H : (2:ℕ)^(i+1)≤2^j := Nat.pow_le_pow_right (by decide) h
      omega
    · have H : (2:ℕ)^(j+1)≤2^i := Nat.pow_le_pow_right (by decide) h
      omega
  have hL : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hW : 0≤c/(2*Real.log 2) := by positivity
  have hOne (i : ℕ) (hi : i∈I) :
      (c/(2*Real.log 2))*(1/(i:ℝ))≤∑ q∈A i,1/(q:ℝ) := by
    have hi0 : (0:ℝ) < i := by exact_mod_cast (ha.trans_le (Finset.mem_Ico.mp hi).1)
    have hPow : (0:ℝ) < ((2^i:ℕ):ℝ) := by positivity
    have he : Real.log ((2^i:ℕ):ℝ)=(i:ℝ)*Real.log 2 := by push_cast; rw [Real.log_pow]
    have H := mul_le_mul_of_nonneg_right (hD i hi)
      (show 0≤1/((2^(i+1):ℕ):ℝ) by positivity)
    have hEq : c*((2^i:ℕ):ℝ)/Real.log ((2^i:ℕ):ℝ)*(1/((2^(i+1):ℕ):ℝ))=
        (c/(2*Real.log 2))*(1/(i:ℝ)) := by
      rw [he,pow_succ,Nat.cast_mul]
      norm_num
      field_simp [hi0.ne',hL.ne',hPow.ne']
      <;> ring
    rw [hEq] at H
    refine H.trans ?_
    change ((A i).card:ℝ)*(1/((2^(i+1):ℕ):ℝ))≤∑ q∈A i,1/(q:ℝ)
    have h := (Finset.sum_const (s:=A i) (1/((2^(i+1):ℕ):ℝ)))
    rw [nsmul_eq_mul] at h
    rw [←h]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq1,hq2⟩ := (Finset.mem_filter.mp hq).2
    have hq0 : (0:ℝ)<(q:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hq1)
    apply one_div_le_one_div_of_le hq0
    exact_mod_cast hq2
  calc
    _ = (c/(2*Real.log 2))*(Real.log (b:ℝ)-Real.log (a:ℝ)) := by ring
    _ ≤ (c/(2*Real.log 2))*∑ i∈I,1/(i:ℝ) :=
      mul_le_mul_of_nonneg_left (seed_harmonic_interval_lower a b ha hab) hW
    _ ≤ ∑ q∈F,1/(q:ℝ) := by
      rw [Finset.mul_sum,Finset.sum_biUnion hDisj]
      exact Finset.sum_le_sum hOne
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hFG (fun _ _ _=>by positivity)

#print axioms pratt_seed_successful_full_dyads_reciprocal
end
end Pratt

