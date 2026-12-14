import Suite.PrattResumeEulerLateUpperIntegerDyad
import Suite.PrattResumeHeightMainTheorem

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- The companion height theorem controls the actual prime dyad with an
absolute O(M/log³ M) exceptional count before normalization. -/
theorem pratt_euler_late_upper_prime_dyad_count :
    ∃ K : ℝ,∀ᶠ M : ℕ in atTop,
      ((prattEulerLateDyadUpperErrors true M K).card:ℝ)≤
        ((2*M:ℕ):ℝ)*(95/(Real.log ((2*M:ℕ):ℝ))^3) := by
  obtain ⟨D,hD,H⟩ := pratt_manuscript_prime_height_final 3 (by norm_num)
  let C := 4*(5*(D+1)+2)
  let C' := 4*C+1
  let K := Real.log (1+(4/Real.log 2)*C'^2)
  have hC : 0≤C := by unfold C; linarith
  refine ⟨K,?_⟩
  have hNM : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hNM)
  have hDouble : Tendsto (fun M : ℕ=>2*M) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro a
    exact ⟨a,fun x hx=>by change a≤2*x; omega⟩
  filter_upwards [hDouble.eventually H,eventually_ge_atTop (17:ℕ),hT.eventually_ge_atTop (1:ℝ)]
    with M hMUpper hM hT₁
  let T := Real.log (Real.log (M:ℝ))
  let T' := Real.log (Real.log ((2*M:ℕ):ℝ))
  have hT0 : 0<T := (by norm_num : (0:ℝ)<1).trans_le hT₁
  obtain ⟨hLog,hTT,hTT'⟩ := pratt_euler_dyad_log_scale M (by omega) hT₁
  have hSub : prattEulerLateDyadUpperErrors true M K⊆prattFullHeightExceptions (2*M) C := by
    intro n hn
    obtain ⟨hDyad,k,hk,hBad⟩ := Finset.mem_filter.mp hn
    obtain ⟨hND,hP⟩ := Finset.mem_filter.mp hDyad
    obtain ⟨hnM,hn2M⟩ := Finset.mem_Ioc.mp hND
    have hnP : n.Prime := hP rfl
    have hn0 : 0<n := hnP.pos
    change n∈(Finset.Icc 17 (2*M)).filter (fun p : ℕ=>p.Prime ∧ C*Real.log (Real.log (p:ℝ))*Real.log (Real.log (Real.log (p:ℝ)))<(height p:ℝ))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,hn2M⟩,hnP,?_⟩
    by_contra! hHigh
    let U := Real.log (Real.log (n:ℝ))
    have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
    have hMLog : 0<Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast (show 1<M by omega))
    have hLogN : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hnP.one_lt)
    have hTn : T≤U := Real.log_le_log hMLog (Real.log_le_log hM0 (by exact_mod_cast hnM.le))
    have hN' : U≤T' := Real.log_le_log hLogN (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hn2M))
    have hU1 : 1≤U := hT₁.trans hTn
    have hU0 : 0<U := by linarith
    have hlogU : Real.log U≤2*T := (by linarith [Real.log_le_sub_one_of_pos hU0] : Real.log U≤U).trans (hN'.trans hTT')
    have HU := mul_le_mul (hN'.trans hTT') hlogU (Real.log_nonneg hU1) (by positivity : 0≤2*T)
    have HU' := mul_le_mul_of_nonneg_left HU hC
    have hInit : initialHeight n=1+height n := by
      unfold initialHeight
      have HFac := Nat.primeFactors_prime_pow (p:=n) (k:=1) (by decide : (1:ℕ)≠0) hnP
      rw [pow_one] at HFac
      rw [HFac,Finset.sup_singleton]
    have hH : (initialHeight n:ℝ)≤C'*T^2 := by
      rw [hInit]
      push_cast
      have hT2 : 1≤T^2 := one_le_pow₀ hT₁
      change (height n:ℝ)≤C*U*Real.log U at hHigh
      unfold C'
      nlinarith only [hT2,HU',hHigh]
    have hk0 : 0<k := by
      have HH : (0:ℝ)<k := hT0.trans hk
      exact_mod_cast HH
    exact (not_lt_of_ge (pratt_euler_late_point_profile_dyad T C' n k hT₁
      (by unfold C';linarith) hn0 hk0 (hLog n hn0 hn2M) hH)) hBad
  have hC₁ : ((prattEulerLateDyadUpperErrors true M K).card:ℝ)≤
      (prattFullHeightExceptions (2*M) C).card := by exact_mod_cast Finset.card_le_card hSub
  apply hC₁.trans
  have hU := hMUpper.2
  simpa only [C,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hU


#print axioms pratt_euler_late_upper_prime_dyad_count
end
end Pratt
