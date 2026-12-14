import Suite.PrattResumeHeightPrimeReciprocalTail

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1950000

theorem pratt_integer_initial_height_typical :
    ∃ C : ℝ, 2≤C ∧ ∀ᶠ M : ℕ in atTop,
      let T := Real.log (Real.log (M:ℝ))
      ((prattBadInitialHeight M C T).card:ℝ)≤(M:ℝ)*(6080/T) := by
  obtain ⟨D,hD,hP⟩:=pratt_manuscript_prime_height_final 3 (by norm_num)
  let C := 4*(5*(D+1)+2)
  have hC : 2≤C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  obtain ⟨N,hN⟩:=eventually_atTop.mp hP
  have HB (M : ℕ) (hM : N≤M) :
      ((prattFullHeightExceptions M C).card:ℝ)≤(M:ℝ)*(95/(Real.log (M:ℝ))^3) := by
    have h := (hN M hM).2
    simpa only [C, show (3:ℝ)=((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] using h
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLg := Real.tendsto_log_atTop.comp hNat
  have hTg := Real.tendsto_log_atTop.comp hLg
  filter_upwards [hTg.eventually (eventually_ge_atTop (max (4:ℝ) (N:ℝ)))] with M HM
  let T := Real.log (Real.log (M:ℝ))
  have hT : 4≤T := (le_max_left _ _).trans HM
  have hNL : (N:ℝ)≤T := (le_max_right _ _).trans HM
  have hNE : (N:ℝ)≤Real.exp T := hNL.trans (by linarith [Real.add_one_le_exp T])
  have he : Real.exp 1≤T := by linarith [Real.exp_one_lt_d9]
  have hLT : 1≤Real.log T := (Real.le_log_iff_exp_le (by linarith)).mpr he
  have hs := pratt_known_prime_height_tail_mass C T M N hT hNE HB
  exact (pratt_bad_initial_height_card M C C T (by linarith) le_rfl hC hT hLT rfl).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))

def prattEulerLateProfileUpperErrors (M : ℕ) (K : ℝ) : Finset ℕ := by
  classical
  let T := Real.log (Real.log (M:ℝ))
  exact (Finset.Icc 1 M).filter (fun n=>∃ k : ℕ, 0<k ∧
    T*prattLateEulerProfile T k+3*Real.log T+K <
      Real.log (1+((phiAt n k).primeFactors.card:ℝ)))

/-- The manuscript's unconditional late upper profile, with an explicit
common exceptional set for all times. It does not assert the surrounding
conditional progression-input lower/ratio profiles. -/
theorem pratt_euler_late_profile_upper_typical :
    ∃ K : ℝ, ∀ᶠ M : ℕ in atTop,
      let T := Real.log (Real.log (M:ℝ))
      ((prattEulerLateProfileUpperErrors M K).card:ℝ)≤(M:ℝ)*(6080/T) := by
  classical
  obtain ⟨C,hC,HC⟩:=pratt_integer_initial_height_typical
  let K := Real.log (1+(2/Real.log 2)*(C+1)^2)
  refine ⟨K,?_⟩
  have hN : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  have hT := Real.tendsto_log_atTop.comp hL
  filter_upwards [HC,hT.eventually (eventually_ge_atTop (1:ℝ)),hL.eventually (eventually_ge_atTop (1:ℝ))]
    with M H h1 h2
  let T := Real.log (Real.log (M:ℝ))
  have hSub : prattEulerLateProfileUpperErrors M K⊆prattBadInitialHeight M C T := by
    intro n hn
    obtain ⟨hI,k,hk,hkbad⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn1,hnM⟩:=Finset.mem_Icc.mp hI
    refine Finset.mem_filter.mpr ⟨hI,?_⟩
    by_contra! hH
    change (initialHeight n:ℝ)≤1+C*T*Real.log T at hH
    have hTp : 0<T := by change 1≤T at h1; linarith
    have h2' : 0<Real.log (M:ℝ) := by change 1≤Real.log (M:ℝ) at h2; linarith
    have hLogN : Real.log (n:ℝ)≤Real.log (M:ℝ) := Real.log_le_log (show 0<(n:ℝ) by exact_mod_cast hn1) (by exact_mod_cast hnM)
    have hLogN' : Real.log (n:ℝ)≤Real.exp T := by
      dsimp [T]
      rwa [Real.exp_log h2']
    have hlogT : Real.log T≤T := by linarith [Real.log_le_sub_one_of_pos hTp]
    have H' := mul_le_mul_of_nonneg_left hlogT (show 0≤C*T by positivity)
    have hH' : (initialHeight n:ℝ)≤(C+1)*T^2 := by
      change 1≤T at h1
      have hsq : 1≤T^2 := one_le_pow₀ h1
      nlinarith only [hH,H',hsq]
    have HB := pratt_euler_late_profile_from_initial_height T (C+1) n k h1 (by linarith) hn1 hk hLogN' hH'
    exact (not_lt_of_ge HB) hkbad
  exact (show ((prattEulerLateProfileUpperErrors M K).card:ℝ)≤(prattBadInitialHeight M C T).card
    by exact_mod_cast Finset.card_le_card hSub).trans H

#print axioms pratt_integer_initial_height_typical
#print axioms pratt_euler_late_profile_upper_typical
end
end Pratt
