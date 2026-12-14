import Suite.PrattResumeTotientLateProfileUpper
import Suite.PrattResumeHeightMainTheorem

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1950000

def prattBadInitialHeight (M : ℕ) (C T : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 M).filter (fun n=>1+C*T*Real.log T<(initialHeight n:ℝ))

def prattLargeBadPrimeFactors (M : ℕ) (C T : ℝ) : Finset ℕ := by
  classical
  exact (prattFullHeightExceptions M C).filter (fun p=>Real.exp T≤(p:ℝ))

theorem pratt_prime_divisor_union_count (M : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P,0<p) :
    (((P.biUnion fun p=>(Finset.Icc 1 M).filter (fun n=>p∣n)).card):ℝ)≤
      (M:ℝ)*(∑ p∈P,1/(p:ℝ)) := by
  classical
  calc
    _ ≤ ∑ p∈P,((((Finset.Icc 1 M).filter (fun n=>p∣n)).card):ℝ) :=
      by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p∈P,(M:ℝ)*(1/(p:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact (pratt_card_positive_multiples_le M p (hP p hp)).trans_eq (by ring)
    _ = _ := by rw [Finset.mul_sum]

theorem pratt_bad_initial_height_card (M : ℕ) (C D T : ℝ)
    (hC : 0≤C) (hDC : C≤D) (hD : 2≤D)
    (hT4 : 4≤T) (hLT : 1≤Real.log T)
    (hL : T=Real.log (Real.log (M:ℝ))) :
    ((prattBadInitialHeight M D T).card:ℝ) ≤ (M:ℝ)*
      (∑ p∈prattLargeBadPrimeFactors M C T,1/(p:ℝ)) := by
  classical
  let E := prattLargeBadPrimeFactors M C T
  let R := E.biUnion (fun p=>(Finset.Icc 1 M).filter (fun n=>p∣n))
  have hTp : 0<T := by linarith
  have hY17 : (17:ℝ)≤Real.exp T := by
    have H := Real.exp_le_exp.mpr (by linarith : (4:ℝ)≤T)
    have H4 : (17:ℝ)≤Real.exp 4 := by
      have H2 : (2.7:ℝ)<Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hh := pow_lt_pow_left₀ H2 (by norm_num : (0:ℝ)≤2.7) (by decide : 4≠0)
      rw [←Real.exp_nat_mul] at hh
      norm_num at hh
      linarith
    exact H4.trans H
  have hS : prattBadInitialHeight M D T⊆R := by
    intro n hn
    obtain ⟨hI,hBig⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn1,hnM⟩:=Finset.mem_Icc.mp hI
    have hNP : n.primeFactors.Nonempty := by
      by_contra! H
      rw [Finset.not_nonempty_iff_eq_empty] at H
      have hN : initialHeight n=1 := by simp [initialHeight,H]
      rw [hN,Nat.cast_one] at hBig
      have hnn : 0≤D*T*Real.log T := by positivity
      linarith
    obtain ⟨p,hp,hmax⟩:=Finset.exists_mem_eq_sup n.primeFactors hNP height
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    have hpM := (Nat.le_of_dvd hn1 hdiv).trans hnM
    have hgt : D*T*Real.log T<(height p:ℝ) := by
      change 1+D*T*Real.log T<(initialHeight n:ℝ) at hBig
      unfold initialHeight at hBig
      rw [hmax,Nat.cast_add,Nat.cast_one] at hBig
      linarith
    have hp0 : 0<(p:ℝ) := by exact_mod_cast hPrime.pos
    have hpY : Real.exp T≤(p:ℝ) := by
      by_contra! h
      have HL := (Real.log_lt_log hp0 h).le
      rw [Real.log_exp] at HL
      have hlog : (Nat.log 2 p:ℝ)*Real.log 2≤Real.log (p:ℝ) := by
        have hpw : (2:ℝ)^Nat.log 2 p≤(p:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hPrime.ne_zero
        have hL := Real.log_le_log (by positivity : 0<(2:ℝ)^Nat.log 2 p) hpw
        rwa [Real.log_pow] at hL
      have h₂ : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
      have H := mul_le_mul_of_nonneg_left h₂ (show 0≤(Nat.log 2 p:ℝ) by positivity)
      have hP : (height p:ℝ)≤Nat.log 2 p := by exact_mod_cast (height_le_log p hPrime)
      have hD2 := mul_le_mul_of_nonneg_right hD hTp.le
      have hD3 := mul_le_mul_of_nonneg_left hLT (show 0≤D*T by positivity)
      nlinarith only [HL,hlog,H,hP,hD2,hD3,hgt]
    have hp17 : 17≤p := by exact_mod_cast hY17.trans hpY
    have hpLog := Real.log_le_log (Real.exp_pos T) hpY
    rw [Real.log_exp] at hpLog
    have hpT : 1≤Real.log (Real.log (p:ℝ)) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    have hpTmax : Real.log (Real.log (p:ℝ))≤T := by
      rw [hL]
      exact Real.log_le_log (by linarith)
        (Real.log_le_log hp0 (by exact_mod_cast hpM))
    have hpR := Real.log_le_log (show 0<Real.log (Real.log (p:ℝ)) by linarith) hpTmax
    have HH := mul_le_mul hpTmax hpR (Real.log_nonneg hpT) hTp.le
    have hA : C*Real.log (Real.log (p:ℝ))*Real.log (Real.log (Real.log (p:ℝ)))≤D*T*Real.log T := by
      have hA1 := mul_le_mul hDC HH (mul_nonneg (by linarith only [hpT]) (Real.log_nonneg hpT)) (by linarith only [hD])
      convert hA1 using 1 <;> ring
    refine Finset.mem_biUnion.mpr ⟨p,?_,Finset.mem_filter.mpr ⟨hI,hdiv⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp17,hpM⟩,hPrime,hA.trans_lt hgt⟩,hpY⟩
  calc
    _ ≤ (R.card:ℝ) := by exact_mod_cast Finset.card_le_card hS
    _ ≤ _ := pratt_prime_divisor_union_count M E (fun p hp=>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1.pos)

#print axioms pratt_bad_initial_height_card
end
end Pratt
