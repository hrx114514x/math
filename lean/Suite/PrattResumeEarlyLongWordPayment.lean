import Suite.PrattResumeEarlyWords
import Suite.PrattResumeEarlyFiniteRenewal
import Suite.PrattResumePressureCriticalMomentBase
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter Set Classical Asymptotics
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- Pay the discarded long terminal runs directly in the literal backward
word enumeration. The stretched exponential follows from the actual length
threshold, so no artificial count of such words is needed. -/
theorem pratt_early_discarded_long_words_summable
    (z σ C : ℝ) (hz : 0<z) (hz1 : z<1) (hσ : 0≤σ) (hC : 0<C)
    (A : ℕ→Finset (List ℕ)) (hA : ∀ p,A p⊆prattEarlyChainWords p p)
    (hLen : ∀ p,∀ v∈A p,Real.log (p:ℝ)≤C*(1+(v.length:ℝ))^44) :
    Summable (fun p=>if p.Prime then prattEarlyWeight σ p*(∑ v∈A p,z^v.length) else 0) := by
  let a := C^(1/44:ℝ)
  let d := -Real.log z/a
  have ha : 0<a := Real.rpow_pos_of_pos hC _
  have hzl := Real.log_neg hz hz1
  have hd : 0<d := div_pos (neg_pos.mpr hzl) ha
  have hN : Tendsto (fun p : ℕ=>(p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  have hO := ((isLittleO_log_rpow_atTop (r:=(1/44:ℝ)) (by norm_num)).comp_tendsto hL).bound
    (show 0<d/3 by positivity)
  have hE : ∀ᶠ p : ℕ in atTop, 1≤Real.log (p:ℝ) ∧
      Real.exp (-d*(Real.log (p:ℝ))^(1/44:ℝ))≤(Real.log (p:ℝ))^(-(3:ℝ)) := by
    filter_upwards [hL.eventually_ge_atTop 1,hO] with p hp hO
    change 1≤Real.log (p:ℝ) at hp
    let L := Real.log (p:ℝ)
    have hL0 : 0<L := zero_lt_one.trans_le hp
    change ‖Real.log L‖≤d/3*‖L^(1/44:ℝ)‖ at hO
    rw [Real.norm_of_nonneg (Real.log_nonneg hp),Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hO
    refine ⟨hp,?_⟩
    change Real.exp (-d*L^(1/44:ℝ))≤L^(-(3:ℝ))
    rw [Real.rpow_def_of_pos hL0 (-(3:ℝ))]
    exact Real.exp_le_exp.mpr (by nlinarith only [hO])
  have hB : ∀ᶠ p : ℕ in atTop, ∀ v∈A p,
      z^v.length≤z⁻¹*(Real.log (p:ℝ))^(-(3:ℝ)) := by
    filter_upwards [hE] with p hp v hv
    let L := Real.log (p:ℝ)
    have hL0 : 0<L := zero_lt_one.trans_le hp.1
    have hG : L^(1/44:ℝ)≤a*(1+(v.length:ℝ)) := by
      refine (Real.rpow_le_rpow hL0.le (hLen p v hv) (by norm_num : (0:ℝ)≤1/44)).trans_eq ?_
      rw [Real.mul_rpow hC.le (by positivity),←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
      norm_num [a]
    have hGe : L^(1/44:ℝ)/a-1≤(v.length:ℝ) := by
      have H := (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using hG)
      linarith only [H]
    have hExp : (v.length:ℝ)*Real.log z≤ -d*L^(1/44:ℝ)+(-Real.log z) := by
      have H := mul_le_mul_of_nonpos_right hGe hzl.le
      convert H using 1 <;> dsimp [d] <;> ring
    calc
      z^v.length = Real.exp ((v.length:ℝ)*Real.log z) := by rw [←Real.rpow_natCast,Real.rpow_def_of_pos hz,mul_comm]
      _ ≤ Real.exp (-d*L^(1/44:ℝ)+(-Real.log z)) := Real.exp_le_exp.mpr hExp
      _ = z⁻¹*Real.exp (-d*L^(1/44:ℝ)) := by rw [Real.exp_add,Real.exp_neg,Real.exp_log hz,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp.2 (by positivity)
  let K := z⁻¹*(2/Real.log 2)
  have hK : 0≤K := by dsimp [K]; positivity
  have hMaj := (prattCriticalMoment_zero_summable 2 (by norm_num)).mul_left K
  have hp0 (p : ℕ) : 0≤(if p.Prime then prattEarlyWeight σ p*(∑ v∈A p,z^v.length) else 0) := by
    split
    · unfold prattEarlyWeight
      exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by positivity)
        (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))) (Finset.sum_nonneg fun _ _=>by positivity)
    · exact le_rfl
  have hDom : ∀ᶠ p : ℕ in atTop,
      (if p.Prime then prattEarlyWeight σ p*(∑ v∈A p,z^v.length) else 0) ≤
        K*prattCriticalMomentTerm 0 2 p := by
    filter_upwards [hE,hB] with p hp hB
    by_cases hP : p.Prime
    · let L := Real.log (p:ℝ)
      have hL0 : 0<L := zero_lt_one.trans_le hp.1
      have hL1 : 1≤L := hp.1
      have hP0 : (0:ℝ)<p := by exact_mod_cast hP.pos
      have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
      have hSum : (∑ v∈A p,z^v.length) ≤ z⁻¹*L^(-(3:ℝ))*(2*L/Real.log 2) := by
        calc
          _ ≤ ∑ v∈A p,z⁻¹*L^(-(3:ℝ)) := Finset.sum_le_sum (hB)
          _ = z⁻¹*L^(-(3:ℝ))*((A p).card:ℝ) := by simp only [Finset.sum_const,nsmul_eq_mul,mul_comm]
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hCard : ((A p).card:ℝ)≤prattFullEarlyMass 1 p := by
              rw [pratt_full_mass_eq_weighted_words]
              simpa only [one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] using
                (show ((A p).card:ℝ)≤(prattEarlyChainWords p p).card by exact_mod_cast Finset.card_le_card (hA p))
            exact hCard.trans ((pratt_full_early_mass_log_bound 1 zero_le_one le_rfl hP).2.trans (by linarith))
      have hW : prattEarlyWeight σ p≤1/(p:ℝ) := by
        unfold prattEarlyWeight
        exact one_div_le_one_div_of_le hP0 (by simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (Real.one_le_rpow hL1 hσ) hP0.le))
      simp only [if_pos hP,prattCriticalMomentTerm,zero_mul,Real.exp_zero]
      refine (mul_le_mul hW hSum (Finset.sum_nonneg (fun _ _=>by positivity)) (by positivity)).trans_eq ?_
      have h3 : L^(-(3:ℝ))=(L^3)⁻¹ := by
        rw [Real.rpow_neg hL0.le, show (3:ℝ)=((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      change _ = K*(1/((p:ℝ)*L^(2:ℝ)))
      rw [h3,Real.rpow_two]
      dsimp [K]
      field_simp [hL0.ne',h2.ne',hP0.ne']
      <;> ring
    · simp [hP,prattCriticalMomentTerm]
  obtain ⟨N,hN⟩ := eventually_atTop.mp hDom
  apply (summable_nat_add_iff N).mp
  exact ((summable_nat_add_iff N).mpr hMaj).of_nonneg_of_le (fun n=>hp0 _) (fun n=>hN _ (by omega))

#print axioms pratt_early_discarded_long_words_summable
end
end Pratt
