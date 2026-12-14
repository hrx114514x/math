import Suite.PrattResumeIteratesSeedChoiceSuccess
import Suite.PrattResumeIteratesFactorBandPrime

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 6000000

private theorem seed_count_11_distinct_large_factors (M p : ℕ) (S : Finset ℕ)
    (hM : 33≤M) (hp : p.Prime) (hp' : p≤2*M)
    (hS : ∀ q∈S,q.Prime ∧ q∣p-1 ∧ M≤q^10) :
    S.card≤11 := by
  have hd : (∏ q∈S,q)∣p-1 := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro q hq r hr h
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS q hq).1 (hS r hr).1).mpr h)
    · exact fun q hq=>(hS q hq).2.1
  have hProd : (∏ q∈S,q)≤2*M := by
    have hpos : 0<p-1 := by have := hp.two_le; omega
    exact (Nat.le_of_dvd hpos hd).trans (by omega)
  have hPower : M^S.card≤(∏ q∈S,q)^10 := by
    rw [←Finset.prod_pow]
    simpa only [Finset.prod_const] using (Finset.prod_le_prod' (fun q hq=>(hS q hq).2.2))
  by_contra h
  have h12 : 12≤S.card := Nat.succ_le_of_lt (lt_of_not_ge h)
  have H : M^12≤(2*M)^10 :=
    (Nat.pow_le_pow_right (by omega : 0<M) h12).trans
      (hPower.trans (Nat.pow_le_pow_left hProd _))
  rw [show 12=2+10 by decide,pow_add,mul_pow] at H
  have H' := Nat.le_of_mul_le_mul_right H (show 0<M^10 by positivity)
  have H₂ : 33^2≤M^2 := Nat.pow_le_pow_left hM _
  omega

/-- Original bounded-depth induction step, using the exact source
at-most-eleven multiplicity, first moments in the actual APs, and
the genuine ordered-stripe preceding depth. Only raw BV is needed. -/
theorem pratt_seed_bounded_depth_growth_from_BV
    (X M D j : ℕ) (e : PrattIteratesSeedChoice) (P : Finset ℕ)
    (hM : 33≤M) (hj : 2≤j)
    (hP : ∀ q∈P,q.Prime ∧ M≤q^10 ∧ q≤D ∧ PrattIteratesSeedAt X e (j-1) q) :
    ((prattSeedPrimeDyad M).card:ℝ)*(∑ q∈P,1/(q:ℝ))-prattSeedBVBudget M D ≤
      11*((((prattSeedPrimeDyad M).filter (fun p=>PrattIteratesSeedAt X e j p)).card):ℝ) := by
  let S := prattSeedPrimeDyad M
  let G := S.filter (fun p=>PrattIteratesSeedAt X e j p)
  let Hit (p : ℕ) := P.filter (fun q=>q∣p-1)
  have hSwap : ∑ q∈P,(prattSeedDyadicAPCount M q:ℝ)=∑ p∈S,((Hit p).card:ℝ) := by
    have hEq (q : ℕ) (hq : q∈P) :
      (prattSeedDyadicAPCount M q:ℝ) = ∑ p∈S,if q∣p-1 then (1:ℝ) else 0 := by
      rw [←pratt_factor_band_prime_shift_count M q (hP q hq).1.two_le,←Finset.sum_filter]
      simp [prattFactorBandCount,S]
    calc
      _ = ∑ q∈P,∑ p∈S,if q∣p-1 then (1:ℝ) else 0 := Finset.sum_congr rfl hEq
      _ = ∑ p∈S,∑ q∈P,if q∣p-1 then (1:ℝ) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [←Finset.sum_filter]
        simp [Hit]
  have hUpper : ∑ p∈S,((Hit p).card:ℝ)≤11*(G.card:ℝ) := by
    calc
      _ ≤ ∑ p∈S,if p∈G then (11:ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpI,hpPrime⟩ := Finset.mem_filter.mp hp
        have hpHigh := (Finset.mem_Ioc.mp hpI).2
        by_cases hg : p∈G
        · rw [if_pos hg]
          exact_mod_cast seed_count_11_distinct_large_factors M p (Hit p) hM hpPrime hpHigh (by
            intro q hq
            obtain ⟨hqp,hqd⟩ := Finset.mem_filter.mp hq
            exact ⟨(hP q hqp).1,hqd,(hP q hqp).2.1⟩)
        · rw [if_neg hg]
          have h0 : Hit p=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
            intro q hq
            obtain ⟨hqp,hqd⟩ := Finset.mem_filter.mp hq
            exact hg (Finset.mem_filter.mpr ⟨hp,pratt_seed_success_prime_shift X j q p e hj
              (hP q hqp).1 hpPrime hqd (hP q hqp).2.2.2⟩))
          simp [h0]
      _ = _ := by
        rw [←Finset.sum_filter]
        have hi : S.filter (fun p=>p∈G)=G := Finset.filter_mem_eq_inter.trans
          (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
        rw [hi]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hWeak : ∑ q∈P,prattSeedBVError M q≤prattSeedBVBudget M D :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq=>Finset.mem_Icc.mpr ⟨(hP q hq).1.two_le,(hP q hq).2.2.1⟩)
      (fun _ _ _=>abs_nonneg _)
  calc
    _ ≤ (S.card:ℝ)*(∑ q∈P,1/(q:ℝ)) - ∑ q∈P,prattSeedBVError M q :=
      sub_le_sub_left hWeak _
    _ ≤ ∑ q∈P,(prattSeedDyadicAPCount M q:ℝ) := by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr ((hP q hq).1.pos)
      have hW := div_le_div_of_nonneg_left (by positivity : 0≤(S.card:ℝ)) hqPos
        (show (q.totient:ℝ)≤(q:ℝ) by exact_mod_cast Nat.totient_le q)
      have H := neg_abs_le ((prattSeedDyadicAPCount M q:ℝ)-(S.card:ℝ)/(q.totient:ℝ))
      change -prattSeedBVError M q ≤ _ at H
      rw [mul_one_div]
      linarith only [hW,H]
    _ ≤ _ := hSwap ▸ hUpper

#print axioms pratt_seed_bounded_depth_growth_from_BV
end
end Pratt

