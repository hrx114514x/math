import Suite.PrattResumePressureDivisorMoments

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem pratt_nat_div_cast_le (M d : ℕ) (hd : 0<d) :
    ((M/d:ℕ):ℝ)≤(M:ℝ)/(d:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast Nat.div_mul_le_self M d

theorem pratt_reciprocal_moment_cover (M : ℕ) (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) :
    let μ := ∑ p∈P,1/(p:ℝ)
    let S := P.biUnion (fun p=>(Finset.Icc 1 M).filter (fun n=>p∣n))
    (max 0 ((M:ℝ)*μ-(P.card:ℝ)))^2 ≤
      (S.card:ℝ)*((M:ℝ)*(μ+μ^2)) := by
  classical
  let μ := ∑ p∈P,1/(p:ℝ)
  let I := Finset.Icc 1 M
  let S := P.biUnion (fun p=>(Finset.Icc 1 M).filter (fun n=>p∣n))
  let f := prattDivisorHits P
  have hf (n : ℕ) : 0≤f n := by
    apply Finset.sum_nonneg
    intro p _
    split_ifs <;> norm_num
  have hs : (M:ℝ)*μ-(P.card:ℝ)≤∑ n∈I,f n := by
    rw [pratt_first_divisor_moment M P (fun p hp=>(hP p hp).pos)]
    calc
      _ = ∑ p∈P,((M:ℝ)/(p:ℝ)-1) := by
        simp only [μ,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
        exact congrArg (fun z:ℝ=>z-(P.card:ℝ))
          (Finset.sum_congr rfl (fun _ _=>by ring))
      _ ≤ _ := Finset.sum_le_sum (fun p hp=>pratt_nat_div_floor_error M p (hP p hp).pos)
  have hM : (∑ n∈I,(f n)^2)≤(M:ℝ)*(μ+μ^2) := by
    rw [pratt_second_divisor_moment M P (fun p hp=>(hP p hp).pos)]
    have hR (p : ℕ) (hp : p∈P) :
        (∑ q∈P,((M/Nat.lcm p q:ℕ):ℝ))≤(M:ℝ)/(p:ℝ)+(M:ℝ)/(p:ℝ)*μ := by
      have hr (q : ℕ) (hq : q∈P.erase p) :
          ((M/Nat.lcm p q:ℕ):ℝ)≤(M:ℝ)/(p:ℝ)*(1/(q:ℝ)) := by
        obtain ⟨hne,hq⟩:=Finset.mem_erase.mp hq
        have hc := (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hne.symm
        rw [hc.lcm_eq_mul]
        have hpos := Nat.mul_pos (hP p hp).pos (hP q hq).pos
        exact (pratt_nat_div_cast_le M _ hpos).trans_eq (by push_cast; ring)
      have hdiag := pratt_nat_div_cast_le M p (hP p hp).pos
      calc
        _ = (∑ q∈P.erase p,((M/Nat.lcm p q:ℕ):ℝ))+((M/p:ℕ):ℝ) := by
          simpa only [Nat.lcm_self] using
            (Finset.sum_erase_add (s:=P) (f:=fun q=>((M/Nat.lcm p q:ℕ):ℝ)) hp).symm
        _ ≤ (∑ q∈P.erase p,(M:ℝ)/(p:ℝ)*(1/(q:ℝ)))+(M:ℝ)/(p:ℝ) :=
          add_le_add (Finset.sum_le_sum hr) hdiag
        _ ≤ _ := by
          rw [←Finset.mul_sum]
          have H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p P)
            (f:=fun q : ℕ=>1/(q:ℝ)) (fun _ _ _=>by positivity)
          have H' := mul_le_mul_of_nonneg_left H (show 0≤(M:ℝ)/(p:ℝ) by positivity)
          linarith only [H']
    calc
      _ ≤ ∑ p∈P,((M:ℝ)/(p:ℝ)+(M:ℝ)/(p:ℝ)*μ) := Finset.sum_le_sum hR
      _ = ∑ p∈P,(M:ℝ)*((1/(p:ℝ))*(1+μ)) := Finset.sum_congr rfl (fun _ _=>by ring)
      _ = _ := by rw [←Finset.mul_sum,←Finset.sum_mul]; change (M:ℝ)*(μ*(1+μ))=_; ring
  change (max 0 ((M:ℝ)*μ-(P.card:ℝ)))^2 ≤ _
  have hmax := max_le (Finset.sum_nonneg (fun n _=>hf n)) hs
  have HC := pratt_finite_hit_Cauchy I f
  change _≤(((I.filter (fun n=>prattDivisorHits P n≠0)).card):ℝ)*_ at HC
  rw [pratt_divisor_hit_support] at HC
  exact (pow_le_pow_left₀ (le_max_left _ _) hmax _).trans
    (HC.trans (mul_le_mul_of_nonneg_left hM (by positivity)))

#print axioms pratt_reciprocal_moment_cover
end
end Pratt
