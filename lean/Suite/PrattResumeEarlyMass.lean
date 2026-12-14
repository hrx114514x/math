import Suite.PrattIterates
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Pratt
set_option maxHeartbeats 3000000
noncomputable section

def prattEarlyMass (z : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1,p => 1+z*∑ q ∈ (p-1).primeFactors,prattEarlyMass z k q

def prattFullEarlyMass (z : ℝ) (p : ℕ) : ℝ := prattEarlyMass z p p

theorem pratt_early_mass_nonneg (z : ℝ) (hz : 0≤z) (k p : ℕ) :
    0≤prattEarlyMass z k p := by
  induction k generalizing p with
  | zero => norm_num [prattEarlyMass]
  | succ k ih =>
    exact add_nonneg zero_le_one (mul_nonneg hz (Finset.sum_nonneg fun q _=>ih q))

theorem pratt_early_mass_mono_reward (z : ℝ) (hz : 0≤z) (hz1 : z≤1) (k p : ℕ) :
    prattEarlyMass z k p≤prattEarlyMass 1 k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold prattEarlyMass
    gcongr
    · exact Finset.sum_nonneg (fun q _=>pratt_early_mass_nonneg z hz k q)
    · exact ih _

theorem pratt_early_mass_stable (z : ℝ) (p k l : ℕ) (hp : p.Prime) (hk : p≤k) (hl : p≤l) :
    prattEarlyMass z k p=prattEarlyMass z l p := by
  induction p using Nat.strong_induction_on generalizing k l with
  | h p ih =>
    cases k with
    | zero => have := hp.two_le; omega
    | succ k =>
      cases l with
      | zero => have := hp.two_le; omega
      | succ l =>
        simp only [prattEarlyMass]
        congr 2
        apply Finset.sum_congr rfl
        intro q hq
        obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
        have hqP := Nat.le_of_dvd (show 0<p-1 by have := hp.two_le; omega) hqd
        exact ih q (by omega) k l hqp (by omega) (by omega)

theorem pratt_full_early_mass_recurrence (z : ℝ) {p : ℕ} (hp : p.Prime) :
    prattFullEarlyMass z p=1+z*∑ q ∈ (p-1).primeFactors,prattFullEarlyMass z q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  simp only [prattFullEarlyMass,prattEarlyMass]
  congr 2
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hqp,hqd,hn⟩ := Nat.mem_primeFactors.mp hq
  exact pratt_early_mass_stable z q k q hqp (Nat.le_of_dvd (by omega) (by simpa using hqd)) le_rfl

theorem pratt_early_mass_one_log_bound (k p : ℕ) (hp : p.Prime) :
    prattEarlyMass 1 k p ≤ 2*Real.log p/Real.log 2-1 := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have one_bound (a : ℕ) (ha : 2≤a) : (1:ℝ)≤2*Real.log a/Real.log 2-1 := by
    have H := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤a by exact_mod_cast ha)
    have H' := (le_div_iff₀ h2).mpr (show 2*Real.log 2≤2*Real.log a by linarith)
    linarith
  induction k generalizing p with
  | zero => exact one_bound p hp.two_le
  | succ k ih =>
    let S := (p-1).primeFactors
    have hpPos : (0:ℝ)<p := by exact_mod_cast hp.pos
    have hpm : 0<p-1 := by have := hp.two_le; omega
    have hpq (q : ℕ) (hq : q∈S) : q.Prime := (Nat.mem_primeFactors.mp hq).1
    change 1+1*(∑ q∈S,prattEarlyMass 1 k q)≤_
    rw [one_mul]
    by_cases hP : p=2
    · subst p
      norm_num [S]
    have hOdd := hp.odd_of_ne_two hP
    have hEven : 2∣p-1 := by obtain ⟨d,hd⟩ := hOdd; exact ⟨d,by omega⟩
    have hmem : 2∈S := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hEven,hpm.ne'⟩
    by_cases hSingle : S={2}
    · rw [hSingle,Finset.sum_singleton]
      have hT (j : ℕ) : prattEarlyMass 1 j 2=1 := by cases j <;> norm_num [prattEarlyMass]
      rw [hT]
      have hp3 : 3≤p := by have := hp.two_le; omega
      have hLog : 3*Real.log 2≤2*Real.log p := by
        have H := Real.log_le_log (by norm_num : (0:ℝ)<(2:ℝ)^3)
          (show (2:ℝ)^3≤(p:ℝ)^2 by
            have H : (3:ℝ)≤p := by exact_mod_cast hp3
            nlinarith)
        simp only [Real.log_pow] at H
        norm_num at H
        linarith
      have H := (le_div_iff₀ h2).mpr hLog
      linarith
    · have hCard : 2≤S.card := by
        by_contra! h
        have H : ({2}:Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hmem
        apply hSingle
        exact (Finset.eq_of_subset_of_card_le H (by simp; omega)).symm
      have hProd : (∏ q∈S,q)≤p-1 := Nat.le_of_dvd hpm (Nat.prod_primeFactors_dvd _)
      have hProdP : 0<∏ q∈S,q := Finset.prod_pos fun q hq=>(hpq q hq).pos
      have hLog : ∑ q∈S,Real.log q ≤Real.log p := by
        rw [← Real.log_prod _ _ (fun q hq=>by exact_mod_cast (hpq q hq).ne_zero),← Nat.cast_prod]
        exact Real.log_le_log (by exact_mod_cast hProdP) (by exact_mod_cast (show (∏ q∈S,q)≤p by omega))
      calc
        _ ≤ 1+∑ q∈S,(2*Real.log q/Real.log 2-1) :=
          add_le_add_left (Finset.sum_le_sum fun q hq=>ih q (hpq q hq)) _
        _ = 1+2*(∑ q∈S,Real.log q)/Real.log 2-S.card := by
          simp only [Finset.sum_sub_distrib,Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [← Finset.sum_div,← Finset.mul_sum]
          ring
        _ ≤ _ := by
          have H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLog (by norm_num : (0:ℝ)≤2)) h2.le
          have HC : (2:ℝ)≤S.card := by exact_mod_cast hCard
          linarith

theorem pratt_full_early_mass_log_bound (z : ℝ) (hz : 0≤z) (hz1 : z≤1) {p : ℕ} (hp : p.Prime) :
    prattFullEarlyMass z p≤prattFullEarlyMass 1 p ∧ prattFullEarlyMass 1 p≤2*Real.log p/Real.log 2-1 :=
  ⟨pratt_early_mass_mono_reward z hz hz1 p p,pratt_early_mass_one_log_bound p p hp⟩
#print axioms pratt_full_early_mass_log_bound
end
end Pratt
