import Suite.PrattResumeDyadicExceptionMass

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 6000000

/-- Two complementary companion dyadic summations, one unweighted
and one reciprocal. All q are assigned to their actual half-open
dyad by (q−1).log2, so neither count is an upper Riemann surrogate. -/
theorem pratt_seed_dyad_count_recip_sum (A : Finset ℕ) (a b : ℕ) (C : ℝ)
    (hC : 0≤C) (hab : a≤b)
    (hA : ∀ q∈A,2^a<q ∧ q≤2^(b+1))
    (hDy : ∀ i∈Finset.Icc a b,
      (((A.filter (fun q=>2^i<q ∧ q≤2^(i+1))).card):ℝ)≤C*((2^i:ℕ):ℝ)) :
    (A.card:ℝ)≤C*((2^(b+1):ℕ):ℝ) ∧
    ∑ q∈A,1/(q:ℝ)≤C*((b-a+1:ℕ):ℝ) := by
  let I := Finset.Icc a b
  let f := fun q : ℕ => (q-1).log2
  let B (i : ℕ) := A.filter (fun q=>2^i<q ∧ q≤2^(i+1))
  have hK (q : ℕ) (hq : q∈A) :
    f q∈I ∧ 2^(f q)<q ∧ q≤2^(f q+1) := by
    obtain ⟨ha,hb⟩ := hA q hq
    have h2a : 0<2^a := by positivity
    have hq' : 0<q-1 := by omega
    have H1 : 2^(f q)≤q-1 := Nat.log2_self_le hq'.ne'
    have H2 : q-1<2^(f q+1) := Nat.lt_log2_self
    have hLo : a≤f q := by
      by_contra! H
      have H' := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show f q+1≤a by omega)
      omega
    have hHi : f q≤b := by
      by_contra! H
      have H' := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show b+1≤f q by omega)
      omega
    exact ⟨Finset.mem_Icc.mpr ⟨hLo,hHi⟩,by omega,by omega⟩
  have hSub (i : ℕ) : A.filter (fun q=>f q=i)⊆B i := by
    intro q hq
    obtain ⟨hqA,hqi⟩ := Finset.mem_filter.mp hq
    have H := (hK q hqA).2
    rw [hqi] at H
    exact Finset.mem_filter.mpr ⟨hqA,H⟩
  have hGeo (n : ℕ) : (∑ i∈Finset.range n,(2:ℝ)^i)≤(2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,pow_succ]; linarith only [ih]
  have hIT : I⊆Finset.range (b+1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  have hS (i : ℕ) (hi : i∈I) : ((A.filter (fun q=>f q=i)).card:ℝ)≤C*((2^i:ℕ):ℝ) :=
    (show ((A.filter (fun q=>f q=i)).card:ℝ)≤((B i).card:ℝ) by exact_mod_cast Finset.card_le_card (hSub i)).trans
      (hDy i hi)
  have hW (i : ℕ) (hi : i∈I) : (∑ q∈A.filter (fun q=>f q=i),1/(q:ℝ))≤C := by
    have H := mul_le_mul_of_nonneg_right (hS i hi) (show 0≤1/((2^i:ℕ):ℝ) by positivity)
    have HE : C*((2^i:ℕ):ℝ)*(1/((2^i:ℕ):ℝ))=C := by
      rw [mul_assoc, mul_one_div_cancel (by positivity : ((2^i:ℕ):ℝ)≠0),mul_one]
    rw [HE] at H
    apply le_trans _ H
    have hEq := Finset.sum_const (s:=A.filter (fun q=>f q=i)) (1/((2^i:ℕ):ℝ))
    rw [nsmul_eq_mul] at hEq
    rw [←hEq]
    apply Finset.sum_le_sum
    intro q hq
    have hqI := (Finset.mem_filter.mp (hSub i hq)).2.1
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hqI.le
  constructor
  · have hEq :=
      Finset.sum_fiberwise_of_maps_to (fun q hq=>(hK q hq).1) (fun _ => (1:ℝ))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hEq
    rw [←hEq]
    calc
      _ ≤ ∑ i∈I,C*((2^i:ℕ):ℝ) := Finset.sum_le_sum hS
      _ = C*(∑ i∈I,(2:ℝ)^i) := by push_cast; rw [Finset.mul_sum]
      _ ≤ _ := by
        push_cast
        apply mul_le_mul_of_nonneg_left _ hC
        exact (Finset.sum_le_sum_of_subset_of_nonneg hIT (fun _ _ _=>by positivity)).trans (hGeo (b+1))
  · rw [←Finset.sum_fiberwise_of_maps_to (fun q hq=>(hK q hq).1) (fun q=>1/(q:ℝ))]
    apply (Finset.sum_le_sum hW).trans_eq
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]
    have H : b+1-a=b-a+1 := by omega
    rw [H,mul_comm]

#print axioms pratt_seed_dyad_count_recip_sum
end
end Pratt

