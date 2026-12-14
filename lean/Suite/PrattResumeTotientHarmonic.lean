import Suite.PrattResumeTotientEuler
import Suite.PrattResumeDivisorHarmonic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

/-- The literal totient-weighted harmonic sum in the two-step sieve. The
    proof expands the finite Euler factor, transposes the divisor and label
    sums, and telescopes the remaining prime-product mass. -/
theorem pratt_totient_harmonic_upper (N : ℕ) (hN : 0<N) :
    (∑ m ∈ Finset.Icc 1 N,1/(m.totient:ℝ)) ≤ Real.exp 1*(1+Real.log (N:ℝ)) := by
  classical
  let S := (Finset.Icc 2 N).filter Nat.Prime
  let I := Finset.Icc 1 N
  let cap : ℝ := 1+Real.log (N:ℝ)
  let f (T : Finset ℕ) : ℝ := ∏ p ∈ T,1/((p:ℝ)-1)
  let d (T : Finset ℕ) : ℕ := ∏ p ∈ T,p
  have hcap : 0≤cap := by
    have H := Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast hN)
    unfold cap
    linarith
  have hS (m : ℕ) (hm : m ∈ I) : m.primeFactors ⊆ S := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      (Nat.le_of_mem_primeFactors hp).trans (Finset.mem_Icc.mp hm).2⟩,Nat.prime_of_mem_primeFactors hp⟩
  have hP (T : Finset ℕ) (hT : T ∈ S.powerset) (p : ℕ) (hp : p ∈ T) :
      2≤p := (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp hT) hp)).1).1
  have hd (T : Finset ℕ) (hT : T ∈ S.powerset) : 0<d T :=
    Finset.prod_pos (fun p hp => (by decide : 0<2).trans_le (hP T hT p hp))
  have hf (T : Finset ℕ) (hT : T ∈ S.powerset) : 0≤f T := by
    apply Finset.prod_nonneg
    intro p hp
    have hpr : (2:ℝ)≤p := by exact_mod_cast hP T hT p hp
    exact div_nonneg zero_le_one (by linarith)
  have hTp (m : ℕ) (hm : m ∈ I) :
      S.powerset.filter (fun T => T ⊆ m.primeFactors) = m.primeFactors.powerset := by
    ext T
    simp only [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨And.right,fun H => ⟨H.trans (hS m hm),H⟩⟩
  have hExpansion (m : ℕ) (hm : m ∈ I) :
      1/(m.totient:ℝ) =
        ∑ T ∈ S.powerset, if T ⊆ m.primeFactors then f T*(1/(m:ℝ)) else 0 := by
    rw [← Finset.sum_filter,hTp m hm,← Finset.sum_mul,← div_eq_mul_one_div]
    exact pratt_totient_reciprocal_expansion m (Finset.mem_Icc.mp hm).1
  have hTr : (∑ m ∈ I,1/(m.totient:ℝ)) =
      ∑ T ∈ S.powerset,f T*(∑ m ∈ I.filter (fun m => T ⊆ m.primeFactors),1/(m:ℝ)) := by
    calc
      _ = ∑ m ∈ I, ∑ T ∈ S.powerset, if T ⊆ m.primeFactors then f T*(1/(m:ℝ)) else 0 :=
        Finset.sum_congr rfl hExpansion
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro T hT
        rw [Finset.mul_sum,Finset.sum_filter]
  have hSub (T : Finset ℕ) :
      I.filter (fun m => T ⊆ m.primeFactors) ⊆ I.filter (fun m => d T ∣ m) := by
    intro m hm
    obtain ⟨hmI,hmF⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hmI,(Finset.prod_dvd_prod_of_subset T m.primeFactors _ hmF).trans
      (Nat.prod_primeFactors_dvd m)⟩
  have hDT (T : Finset ℕ) (hT : T ∈ S.powerset) :
      (∑ m ∈ I.filter (fun m => T ⊆ m.primeFactors),1/(m:ℝ)) ≤ cap/(d T:ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (hSub T) (fun _ _ _ => by positivity)).trans ?_
    exact pratt_harmonic_multiples N (d T) hN (hd T hT)
  rw [hTr]
  calc
    _ ≤ ∑ T ∈ S.powerset,f T*(cap/(d T:ℝ)) :=
      Finset.sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left (hDT T hT) (hf T hT))
    _ = (∑ T ∈ S.powerset,∏ p ∈ T,1/((p:ℝ)*((p:ℝ)-1)))*cap := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T _
      rw [show f T*(cap/(d T:ℝ))=(f T/(d T:ℝ))*cap by ring]
      congr 1
      unfold f d
      rw [Nat.cast_prod,← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p _
      rw [div_div,mul_comm ((p:ℝ)-1)]
    _ ≤ _ := by
      rw [← Finset.prod_one_add]
      exact mul_le_mul_of_nonneg_right
        (pratt_reciprocal_adjacent_prime_product N hN S (Finset.filter_subset _ _)) hcap

#print axioms pratt_totient_harmonic_upper
end
end Pratt
