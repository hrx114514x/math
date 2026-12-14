import Suite.PrattResumeIteratesFactorBandPrime
import Suite.PrattResumeIteratesSourceFactorBand

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Arithmetic at the source k=floor(ηT/3): a variance bounded by
N(3μ+3) and μ=ηT+O(1) charge a fraction O(1/(ηT)). -/
theorem pratt_source_factorband_few_numeric (U μ X F : ℝ)
    (hU : 1≤U) (hX : 0≤X) (hF : 0≤F)
    (hL : 2*U/3≤μ) (hH : μ≤2*U)
    (hV : (μ-(⌊U/3⌋₊:ℝ))^2*F≤X*(3*μ+3)) :
    F≤81*X/U := by
  have hU0 : 0<U := by linarith
  have hk : (⌊U/3⌋₊:ℝ)≤U/3 := Nat.floor_le (by positivity)
  have hGap : U/3≤μ-(⌊U/3⌋₊:ℝ) := by linarith
  have Hsq := pow_le_pow_left₀ (by positivity : 0≤U/3) hGap 2
  have HH := (mul_le_mul_of_nonneg_right Hsq hF).trans hV
  have HU : 3*μ+3≤9*U := by linarith
  have HP := HH.trans (mul_le_mul_of_nonneg_left HU hX)
  apply (le_div_iff₀ hU0).mpr
  apply (mul_le_mul_right hU0).mp
  nlinarith only [HP]

theorem pratt_source_factorband_mu_eventual (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    ∀ᶠ M : ℕ in atTop,
    let T := Real.log (Real.log (M:ℝ))
    let P := prattIteratesSourceFactorBand η T
    let μ := ∑ q∈P,1/(q:ℝ)
    let ν := ∑ q∈P,1/((q:ℝ)-1)
    1≤η*T ∧ 2*(η*T)/3≤μ ∧ μ≤2*(η*T) ∧ 2*(η*T)/3≤ν ∧ ν≤2*(η*T) := by
  let C : ℝ := 2*|prattLabelMertensError|+Real.log 10+2
  have hC : 2≤C := by unfold C; linarith only [abs_nonneg prattLabelMertensError,Real.log_nonneg (by norm_num : (1:ℝ)≤10)]
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hNat)
  filter_upwards [hT.eventually_ge_atTop (3*C/η)] with M hM
  let T := Real.log (Real.log (M:ℝ))
  change 3*C/η≤T at hM
  have HH := (div_le_iff₀ hη).mp hM
  have H₀ : 0≤T := (by positivity : 0≤3*C/η).trans hM
  have hGap : (10:ℝ)≤Real.exp (η*T) := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<10)]
    apply Real.exp_le_exp.mpr
    unfold C at HH
    linarith only [HH,abs_nonneg prattLabelMertensError, Real.log_nonneg (by norm_num : (1:ℝ)≤10)]
  obtain ⟨Hμ,Hν⟩ := pratt_iterates_source_factor_band_mass η T hη1.le H₀ hGap
  obtain ⟨Hμ₁,Hμ₂⟩ := abs_le.mp Hμ
  obtain ⟨Hν₁,Hν₂⟩ := abs_le.mp Hν
  change 1≤η*T ∧ 2*(η*T)/3≤(∑ q∈prattIteratesSourceFactorBand η T,1/(q:ℝ)) ∧
    (∑ q∈prattIteratesSourceFactorBand η T,1/(q:ℝ))≤2*(η*T) ∧
    2*(η*T)/3≤(∑ q∈prattIteratesSourceFactorBand η T,1/((q:ℝ)-1)) ∧
    (∑ q∈prattIteratesSourceFactorBand η T,1/((q:ℝ)-1))≤2*(η*T)
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [HH,hC]
  · unfold C at HH
    linarith only [HH,Hμ₁,hC]
  · unfold C at HH
    unfold C at hC
    nlinarith only [HH,Hμ₂,hC]
  · unfold C at HH
    linarith only [HH,Hν₁,hC]
  · unfold C at HH
    unfold C at hC
    nlinarith only [HH,Hν₂,hC]

def prattSourceIntegerFew (M : ℕ) (η : ℝ) : Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  prattFactorBandFew (Finset.Ioc M (2*M)) (prattIteratesSourceFactorBand η T) id ⌊η*T/3⌋₊

def prattSourceShiftedPrimeFew (M : ℕ) (η : ℝ) : Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  prattFactorBandFew (prattSeedPrimeDyad M) (prattIteratesSourceFactorBand η T) (fun p=>p-1) ⌊η*T/3⌋₊

/-- The original common integer exception, not multiplied by the
number of progression choices. -/
theorem pratt_source_integer_few_count (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    ∀ᶠ M : ℕ in atTop,
    (prattSourceIntegerFew M η).card≤81*(M:ℝ)/(η*Real.log (Real.log (M:ℝ))) := by
  filter_upwards [pratt_source_factorband_mu_eventual η hη hη1,eventually_ge_atTop (2:ℕ)]
    with M H hM
  let T := Real.log (Real.log (M:ℝ))
  let P := prattIteratesSourceFactorBand η T
  let μ := ∑ q∈P,1/(q:ℝ)
  let U := η*T
  let k := ⌊U/3⌋₊
  obtain ⟨hU,hμL,hμH,_,_⟩ := H
  change 1≤U at hU
  change 2*U/3≤μ at hμL
  change μ≤2*U at hμH
  have hμ : 0≤μ := Finset.sum_nonneg (fun _ _=>by positivity)
  obtain ⟨hCard,hP⟩ := pratt_iterates_source_factor_band_size M η hM
  have hP1 (q : ℕ) (hq : q∈P) : q.Prime := (hP q hq).1
  have hM1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have hM0 : 0≤(M:ℝ) := by positivity
  have hPM : (P.card:ℝ)≤M := by
    refine hCard.trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1/10:ℝ)≤1)
  have hPS : (P.card:ℝ)^2≤M := by
    apply (pow_le_pow_left₀ (by positivity) hCard 2).trans
    rw [←Real.rpow_mul_natCast hM0]
    have H := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1/10:ℝ)*(2:ℕ)≤1)
    simpa using H
  have hk : (k:ℝ)≤μ := by
    have hF : (k:ℝ)≤U/3 := Nat.floor_le (by linarith)
    linarith only [hF,hU,hμL]
  have HV := pratt_factor_band_integer_dyad_few_count M k P hP1 hk
  change (μ-(k:ℝ))^2*((prattSourceIntegerFew M η).card:ℝ)≤(M:ℝ)*μ+(1+2*μ)*(P.card:ℝ)+(P.card:ℝ)^2 at HV
  have HH : (μ-(k:ℝ))^2*((prattSourceIntegerFew M η).card:ℝ)≤(M:ℝ)*(3*μ+3) := by
    have Hmul := mul_le_mul_of_nonneg_left hPM (show 0≤1+2*μ by linarith)
    nlinarith only [HV,Hmul,hPS,hM0]
  exact pratt_source_factorband_few_numeric U μ M (prattSourceIntegerFew M η).card
    hU hM0 (by positivity) hμL hμH HH

/-- Only the actual BV modulus-error budget is required for this
shifted-prime common exception. Its source moduli are ≤x^(1/4). -/
theorem pratt_source_shifted_prime_few_count (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (hBV : ∀ᶠ M : ℕ in atTop,
      prattSeedBVBudget M ⌊(M:ℝ)^(1/4:ℝ)⌋₊≤((prattSeedPrimeDyad M).card:ℝ)) :
    ∀ᶠ M : ℕ in atTop,
    (prattSourceShiftedPrimeFew M η).card≤
      81*((prattSeedPrimeDyad M).card:ℝ)/(η*Real.log (Real.log (M:ℝ))) := by
  filter_upwards [pratt_source_factorband_mu_eventual η hη hη1,hBV,eventually_ge_atTop (2:ℕ)]
    with M H hBV hM
  let T := Real.log (Real.log (M:ℝ))
  let P := prattIteratesSourceFactorBand η T
  let μ := ∑ q∈P,1/((q:ℝ)-1)
  let U := η*T
  let k := ⌊U/3⌋₊
  let D := ⌊(M:ℝ)^(1/4:ℝ)⌋₊
  let X := (prattSeedPrimeDyad M).card
  obtain ⟨hU,_,_,hμL,hμH⟩ := H
  change 1≤U at hU
  change 2*U/3≤μ at hμL
  change μ≤2*U at hμH
  change prattSeedBVBudget M D≤(X:ℝ) at hBV
  have hμ : 0≤μ := by linarith only [hμL,hU]
  obtain ⟨_,hP⟩ := pratt_iterates_source_factor_band_size M η hM
  have hP1 (q : ℕ) (hq : q∈P) : q.Prime := (hP q hq).1
  have hM1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have hM0 : 0≤(M:ℝ) := by positivity
  have hD (q : ℕ) (hq : q∈P) : q≤D :=
    (Nat.le_floor_iff (Real.rpow_nonneg hM0 _)).mpr ((hP q hq).2.trans
      (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1/10:ℝ)≤1/4)))
  have hDD (q : ℕ) (hq : q∈P) (r : ℕ) (hr : r∈P) (_ : q≠r) : q*r≤D := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg hM0 _)).mpr
    push_cast
    have H := mul_le_mul (hP q hq).2 (hP r hr).2 (by positivity) (by positivity)
    rw [←Real.rpow_add (by linarith : 0<(M:ℝ))] at H
    exact H.trans (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1/10:ℝ)+1/10≤1/4))
  have hk : (k:ℝ)≤μ := by
    have hF : (k:ℝ)≤U/3 := Nat.floor_le (by linarith)
    linarith only [hF,hU,hμL]
  have HV := pratt_factor_band_prime_shift_few_count M D k P hP1 hD hDD hk
  change (μ-(k:ℝ))^2*((prattSourceShiftedPrimeFew M η).card:ℝ)≤(X:ℝ)*μ+(3+2*μ)*prattSeedBVBudget M D at HV
  have HH : (μ-(k:ℝ))^2*((prattSourceShiftedPrimeFew M η).card:ℝ)≤(X:ℝ)*(3*μ+3) := by
    have Hmul := mul_le_mul_of_nonneg_left hBV (show 0≤3+2*μ by linarith)
    nlinarith only [HV,Hmul]
  exact pratt_source_factorband_few_numeric U μ X (prattSourceShiftedPrimeFew M η).card
    hU (by positivity) (by positivity) hμL hμH HH

#print axioms pratt_source_integer_few_count
#print axioms pratt_source_shifted_prime_few_count
end
end Pratt
