import Suite.PrattResumeLabelPrimeGeometric
import Suite.PrattResumeLabelDivisorMoment
import Mathlib.Analysis.PSeries

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3100000

theorem pratt_lcm_same_prime_powers (p k j : ℕ) :
    (p^k).lcm (p^j)=p^(max k j) := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (Nat.pow_dvd_pow p (le_max_left _ _)) (Nat.pow_dvd_pow p (le_max_right _ _))
  · rcases le_total k j with H|H
    · rw [max_eq_right H]; exact Nat.dvd_lcm_right _ _
    · rw [max_eq_left H]; exact Nat.dvd_lcm_left _ _

/-- The actual two prime-power sums in the centered forcing term
    have a uniform bound, independently of every finite truncation. -/
theorem pratt_repeated_prime_lcm_budget :
    ∃ C : ℝ,0≤C ∧ ∀ (P K : Finset ℕ),
      (∀ p∈P,p.Prime) → (∀ k∈K,2≤k) →
      (∑ i∈P×ˢK,∑ j∈P×ˢK,
        Real.log (i.1:ℝ)*Real.log (j.1:ℝ)/(((i.1^i.2).lcm (j.1^j.2):ℕ):ℝ))≤C := by
  classical
  let H := ∑' p : ℕ, 1/(p:ℝ)^(3/2:ℝ)
  have HS : Summable (fun p : ℕ=>1/(p:ℝ)^(3/2:ℝ)) := by
    simp only [one_div]
    exact Real.summable_nat_rpow_inv.mpr (by norm_num)
  have H₀ : 0≤H := tsum_nonneg (fun p=>by positivity)
  refine ⟨(68*H)^2+256*H,by positivity,fun P K hP hK=>?_⟩
  let L (p r : ℕ) := ∑ k∈K,∑ j∈K,Real.log (p:ℝ)*Real.log (r:ℝ)/
    (((p^k).lcm (r^j):ℕ):ℝ)
  let A (p : ℕ) := (Real.log (p:ℝ))*(∑ k∈K,1/(p:ℝ)^k)
  let B (p : ℕ) := (Real.log (p:ℝ))^2*16/(p:ℝ)^2
  have hA0 (p : ℕ) (hp : p∈P) : 0≤A p := by
    unfold A
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)) (Finset.sum_nonneg (fun _ _=>by positivity))
  have hLneq (p r : ℕ) (hp : p∈P) (hr : r∈P) (h : p≠r) : L p r=A p*A r := by
    have HC (k j : ℕ) := ((Nat.coprime_primes (hP p hp) (hP r hr)).mpr h).pow k j
    unfold L A
    simp_rw [(HC _ _).lcm_eq_mul,Nat.cast_mul,Nat.cast_pow]
    symm
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_assoc,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hLeq (p : ℕ) (hp : p∈P) : L p p≤B p := by
    unfold L B
    simp_rw [pratt_lcm_same_prime_powers,Nat.cast_pow,pow_two,div_eq_mul_inv,←Finset.mul_sum]
    have hℓ : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
    have HH := mul_le_mul_of_nonneg_left
      (by simpa only [one_div,pow_two] using pratt_repeated_prime_double_geometric p (hP p hp).two_le K hK :
        (∑ k∈K,∑ j∈K,((p:ℝ)^(max k j))⁻¹)≤16/((p:ℝ)*(p:ℝ)))
      (mul_nonneg hℓ hℓ)
    exact HH.trans_eq (by ring)
  have hA (p : ℕ) (hp : p∈P) : A p≤68/(p:ℝ)^(3/2:ℝ) := by
    have hp' : 1≤(p:ℝ) := by exact_mod_cast (hP p hp).one_lt.le
    have hpp : 0<(p:ℝ) := by positivity
    have hPow : (p:ℝ)^(3/2:ℝ)≤(p:ℝ)^2 := by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hp' (by norm_num)
    have hl : Real.log (p:ℝ)≤1+(Real.log (p:ℝ))^2 := by nlinarith [sq_nonneg (Real.log (p:ℝ)-1/2)]
    calc
      _ ≤ Real.log (p:ℝ)*(4/(p:ℝ)^2) := mul_le_mul_of_nonneg_left
        (pratt_repeated_prime_single_geometric p (hP p hp).two_le K hK) (Real.log_nonneg hp')
      _ ≤ (1+(Real.log (p:ℝ))^2)*(4/(p:ℝ)^2) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = 4*(1/(p:ℝ)^2+(Real.log (p:ℝ))^2/(p:ℝ)^2) := by ring
      _ ≤ 4*(1/(p:ℝ)^(3/2:ℝ)+16/(p:ℝ)^(3/2:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (one_div_le_one_div_of_le (by positivity) hPow)
          (pratt_log_square_power_majorant _ hp')) (by norm_num)
      _ = _ := by ring
  have hB (p : ℕ) (hp : p∈P) : B p≤256/(p:ℝ)^(3/2:ℝ) := by
    unfold B
    have FH := pratt_log_square_power_majorant (p:ℝ) (by exact_mod_cast (hP p hp).one_lt.le)
    calc
      _ = 16*((Real.log (p:ℝ))^2/(p:ℝ)^2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left FH (by norm_num : (0:ℝ)≤16)).trans_eq (by ring)
  have hS : (∑ p∈P,1/(p:ℝ)^(3/2:ℝ))≤H := HS.sum_le_tsum _ (fun _ _=>by positivity)
  have HA : (∑ p∈P,A p)≤68*H := calc
    _ ≤ ∑ p∈P,68/(p:ℝ)^(3/2:ℝ) := Finset.sum_le_sum hA
    _ = 68*(∑ p∈P,1/(p:ℝ)^(3/2:ℝ)) := by simp only [Finset.mul_sum,mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by norm_num)
  have HB : (∑ p∈P,B p)≤256*H := calc
    _ ≤ ∑ p∈P,256/(p:ℝ)^(3/2:ℝ) := Finset.sum_le_sum hB
    _ = 256*(∑ p∈P,1/(p:ℝ)^(3/2:ℝ)) := by simp only [Finset.mul_sum,mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by norm_num)
  simp_rw [Finset.sum_product]
  have HD : (∑ p∈P,∑ k∈K,∑ r∈P,∑ j∈K,Real.log (p:ℝ)*Real.log (r:ℝ)/
          (((p^k).lcm (r^j):ℕ):ℝ))=∑ p∈P,∑ r∈P,L p r := by
    apply Finset.sum_congr rfl
    intro p hp
    unfold L
    rw [Finset.sum_comm]
  rw [HD]
  calc
    _ ≤ ∑ p∈P,∑ r∈P,(A p*A r+if p=r then B p else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro r hr
      by_cases H : p=r
      · subst r
        rw [if_pos rfl]
        exact (hLeq p hp).trans (le_add_of_nonneg_left (mul_nonneg (hA0 p hp) (hA0 p hp)))
      · rw [hLneq p r hp hr H,if_neg H,add_zero]
    _ = (∑ p∈P,A p)^2+∑ p∈P,B p := by
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_coe]
      rw [pow_two,Finset.sum_mul]
      simp only [Finset.mul_sum,Finset.sum_congr rfl (fun _ h=>if_pos h)]
    _ ≤ _ := add_le_add
      (pow_le_pow_left₀ (Finset.sum_nonneg hA0) HA 2) HB

#print axioms pratt_repeated_prime_lcm_budget
end
end Pratt
