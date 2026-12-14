import Suite.PrattResumeIteratesSeedSieveUniform
import Suite.PrattResumeIteratesSeedDyadSieveSum

namespace Pratt
open Filter Classical
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

/-- Full actual two-class q-range summation in the companion small
multiplier step. The first output is card; the second is reciprocal
weight. Both use only the already proved Selberg sieve. -/
theorem pratt_seed_small_multiplier_global_two_class :
    ∃ C : ℝ, 0<C ∧ ∃ M₀ : ℕ, ∀ (m p a b : ℕ) (A : Finset ℕ),
      0<m → p.Prime → 0<a → a≤b → M₀≤2^a →
      (∀ q∈A,2^a<q ∧ q≤2^(b+1) ∧ q.Prime ∧ (m*p*q+1).Prime) →
      let E := C*((m:ℝ)/(m.totient:ℝ))/((a:ℝ)*Real.log 2)^2
      ((A.card:ℝ)≤E*((2^(b+1):ℕ):ℝ)) ∧
        (∑ q∈A,1/(q:ℝ))≤E*((b-a+1:ℕ):ℝ) := by
  obtain ⟨C,hC,hE⟩ := pratt_seed_small_multiplier_two_class_uniform
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.mp hE
  refine ⟨C,hC,M₀,?_⟩
  intro m p a b A hm hp ha hab hM hA
  dsimp only
  let E := C*((m:ℝ)/(m.totient:ℝ))/((a:ℝ)*Real.log 2)^2
  have hE0 : 0≤E := by dsimp [E]; positivity
  apply pratt_seed_dyad_count_recip_sum A a b E hE0 hab (fun q hq=>⟨(hA q hq).1,(hA q hq).2.1⟩)
  intro i hi
  have hai := (Finset.mem_Icc.mp hi).1
  have hMi := hM.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hai)
  have hS : A.filter (fun q=>2^i<q ∧ q≤2^(i+1))⊆prattSeedTwoClassPrimes (2^i) (m*p) := by
    intro q hq
    obtain ⟨hqA,hqL,hqU⟩ := Finset.mem_filter.mp hq
    obtain ⟨_,_,hqP,hqq⟩ := hA q hqA
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqL,by simpa [pow_succ,mul_comm] using hqU⟩,
      hqP,hqq⟩
  apply (show (((A.filter (fun q=>2^i<q ∧ q≤2^(i+1))).card):ℝ)≤
    ((prattSeedTwoClassPrimes (2^i) (m*p)).card:ℝ) by exact_mod_cast Finset.card_le_card hS).trans
  apply (hM₀ (2^i) hMi m p hm hp).trans
  have H : (a:ℝ)*Real.log 2≤Real.log ((2^i:ℕ):ℝ) := by
    push_cast
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hai) (Real.log_pos (by norm_num)).le
  have hL : 0<(a:ℝ)*Real.log 2 := mul_pos (by exact_mod_cast ha) (Real.log_pos (by norm_num))
  have hPow := pow_le_pow_left₀ hL.le H 2
  apply (div_le_div_of_nonneg_left (by positivity) (show 0<((a:ℝ)*Real.log 2)^2 by positivity) hPow).trans_eq
  dsimp [E]
  ring

/-- Full count and reciprocal sum of actual one-class multiplier
dyads, then transport reciprocal mass to the genuine AP primes
d*m+1 (not to the multiplier itself). The only cut premise is that
the chosen cutoff primes do not wrongly divide the actual modulus. -/
theorem pratt_seed_one_class_global (κ : ℝ) (hκ : 1952≤κ) :
    ∃ C : ℝ,0<C ∧ ∃ M₀ : ℕ,∀ (d a b : ℕ) (A : Finset ℕ),
      0<d→0<a→a≤b→M₀≤2^a→
      (∀ m∈A,2^a<m ∧ m≤2^(b+1) ∧ (d*m+1).Prime) →
      (∀ i∈Finset.Icc a b, ∀ p∈cutoffPrimes ⌊Real.exp (Real.log ((2^i:ℕ):ℝ)/κ)⌋₊,p∣d→p=d) →
      let E := C/((a:ℝ)*Real.log 2)
      (A.card:ℝ)≤E*((2^(b+1):ℕ):ℝ) ∧
        (∑ m∈A,1/((d*m+1:ℕ):ℝ))≤(E*((b-a+1:ℕ):ℝ))/(d:ℝ) := by
  obtain ⟨C,hC,hE⟩ := pratt_seed_one_class_multiplier_uniform κ hκ
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.mp hE
  refine ⟨C,hC,M₀,?_⟩
  intro d a b A hd ha hab hM hA hInit
  dsimp only
  let E := C/((a:ℝ)*Real.log 2)
  have hE0 : 0≤E := by dsimp [E]; positivity
  have H := pratt_seed_dyad_count_recip_sum A a b E hE0 hab
    (fun m hm=>⟨(hA m hm).1,(hA m hm).2.1⟩) ?_
  · refine ⟨H.1,?_⟩
    have hd0 : (0:ℝ)<d := by exact_mod_cast hd
    have hU (m : ℕ) (hm : m∈A) : 1/((d*m+1:ℕ):ℝ)≤(1/(m:ℝ))/(d:ℝ) := by
      have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m from (by positivity : 0<(2:ℕ)^a).trans (hA m hm).1)
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      nlinarith only [show 0≤(d:ℝ)*(m:ℝ) by positivity]
    apply (Finset.sum_le_sum hU).trans
    rw [←Finset.sum_div]
    exact div_le_div_of_nonneg_right H.2 hd0.le
  · intro i hi
    have hai := (Finset.mem_Icc.mp hi).1
    have hMi := hM.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hai)
    have hS : A.filter (fun m=>2^i<m ∧ m≤2^(i+1))⊆prattSeedOneClassMultipliers (2^i) d := by
      intro m hm
      obtain ⟨hmA,hmL,hmU⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hmL,by simpa [pow_succ,mul_comm] using hmU⟩,
        (hA m hmA).2.2⟩
    apply (show (((A.filter (fun m=>2^i<m ∧ m≤2^(i+1))).card):ℝ)≤
      ((prattSeedOneClassMultipliers (2^i) d).card:ℝ) by exact_mod_cast Finset.card_le_card hS).trans
    apply (hM₀ (2^i) hMi d hd (hInit i hi)).trans
    have H : (a:ℝ)*Real.log 2≤Real.log ((2^i:ℕ):ℝ) := by
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hai) (Real.log_pos (by norm_num)).le
    have hL : 0<(a:ℝ)*Real.log 2 := mul_pos (by exact_mod_cast ha) (Real.log_pos (by norm_num))
    apply (div_le_div_of_nonneg_left (by positivity) hL H).trans_eq
    dsimp [E]
    ring

#print axioms pratt_seed_small_multiplier_global_two_class
#print axioms pratt_seed_one_class_global
end
end Pratt

