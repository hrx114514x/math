import Suite.PrattResumeIteratesSeedSmallMultiplierSieve
import Suite.PrattResumeIteratesSeedOneClassSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter Classical
open scoped Topology
noncomputable section
set_option maxHeartbeats 6500000

private theorem pratt_seed_sieve_endpoint_eventual :
    ∀ᶠ M : ℕ in atTop, 1+4*Real.exp (Real.log (M:ℝ)/4)≤
      (M:ℝ)/(Real.log (M:ℝ))^2 := by
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have H := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<3/4)).comp_tendsto hNat).bound
    (show (0:ℝ)<1/5 by norm_num)
  filter_upwards [H,eventually_ge_atTop (2:ℕ)] with M hM hM2
  have hM1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have hM0 : (0:ℝ)<M := zero_lt_one.trans_le hM1
  have hM1' : (1:ℝ)<M := by exact_mod_cast (show 1<M by omega)
  let V := Real.log (M:ℝ)
  have hV : 0<V := Real.log_pos hM1'
  have h : V^2≤(1/5)*(M:ℝ)^(3/4:ℝ) := by
    change ‖(Real.log (M:ℝ))^(2:ℝ)‖≤_ at hM
    rw [Real.rpow_two,Real.norm_of_nonneg (show 0≤(Real.log (M:ℝ))^2 by positivity)] at hM
    simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.rpow_nonneg hM0.le _)] using hM
  have hE : Real.exp (Real.log (M:ℝ)/4)=(M:ℝ)^(1/4:ℝ) := by
    rw [Real.rpow_def_of_pos hM0]
    congr 1
    ring
  rw [hE]
  have hPow1 : (1:ℝ)≤(M:ℝ)^(1/4:ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have HC : (M:ℝ)^(1/4:ℝ)*(M:ℝ)^(3/4:ℝ)=(M:ℝ) := by
    rw [←Real.rpow_add hM0,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one]
  apply (le_div_iff₀ (show 0<V^2 by positivity)).mpr
  have H₁ := mul_le_mul_of_nonneg_right (show 1+4*(M:ℝ)^(1/4:ℝ)≤5*(M:ℝ)^(1/4:ℝ) by linarith) 
    (show 0≤V^2 by positivity)
  have H₂ := mul_le_mul_of_nonneg_left h (show 0≤5*(M:ℝ)^(1/4:ℝ) by positivity)
  nlinarith only [H₁,H₂,HC]

/-- Fully absorbed companion small-m bound on each literal q dyad.
The constant is uniform in m and the first prime child p. -/
theorem pratt_seed_small_multiplier_two_class_uniform :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ M : ℕ in atTop,
      ∀ m p : ℕ, 0<m → p.Prime →
      ((prattSeedTwoClassPrimes M (m*p)).card:ℝ) ≤
        C*((m:ℝ)/(m.totient:ℝ))*(M:ℝ)/(Real.log (M:ℝ))^2 := by
  let c₀ := (1952:ℝ)
  let C := 2*Real.exp (4/3)*(8*c₀)^2+1
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop)
  filter_upwards [pratt_seed_sieve_endpoint_eventual,hLog.eventually_ge_atTop (c₀*Real.log 2)] with M hEnd hL
  intro m p hm hp
  let V := Real.log (M:ℝ)
  let t := V/c₀
  have hV : 0<V := (show 0<c₀*Real.log 2 by dsimp [c₀]; positivity).trans_le hL
  have ht : Real.log 2≤t := (le_div_iff₀ (by dsimp [c₀]; norm_num)).mpr (by simpa only [mul_comm] using hL)
  have htM : 1952*t≤V := by dsimp [t,c₀]; linarith
  have H := pratt_seed_small_multiplier_two_class_dyad M m p t hm hp ht htM
  have hm0 : (0:ℝ)<m := by exact_mod_cast hm
  have hmφ : (0:ℝ)<m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hRat : 1≤(m:ℝ)/(m.totient:ℝ) := (le_div_iff₀ hmφ).mpr
    (by simpa only [one_mul] using (show (m.totient:ℝ)≤(m:ℝ) by exact_mod_cast Nat.totient_le m))
  have hRatM : (M:ℝ)≤((m:ℝ)/(m.totient:ℝ))*(M:ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hRat (show (0:ℝ) ≤ (M:ℝ) by positivity)
  have hEnd' := hEnd.trans (div_le_div_of_nonneg_right hRatM (show 0≤V^2 by positivity))
  have hId : (M:ℝ)*Real.exp (4/3)*(8/t)^2*(2*((m:ℝ)/(m.totient:ℝ)))=
    (C-1)*((m:ℝ)/(m.totient:ℝ))*(M:ℝ)/V^2 := by
    dsimp [t,C]
    field_simp [hV.ne',hmφ.ne',show c₀≠0 by dsimp [c₀]; norm_num]
    ring
  rw [hId] at H
  apply H.trans
  have hDif : (C-1)*((m:ℝ)/(m.totient:ℝ))*(M:ℝ)/V^2+
      ((m:ℝ)/(m.totient:ℝ))*(M:ℝ)/V^2=C*((m:ℝ)/(m.totient:ℝ))*(M:ℝ)/V^2 := by ring
  linarith only [hEnd',hDif]

/-- Fully absorbed companion one-class dyad with selectable finite
cutoff exponent. The hypothesis is only absence of small factors of
the actual progression modulus, not a Brun--Titchmarsh estimate. -/
theorem pratt_seed_one_class_multiplier_uniform (κ : ℝ) (hκ : 1952≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ M : ℕ in atTop,
      ∀ d : ℕ, 0<d →
      (∀ p∈cutoffPrimes ⌊Real.exp (Real.log (M:ℝ)/κ)⌋₊,p∣d→p=d) →
      ((prattSeedOneClassMultipliers M d).card:ℝ)≤C*(M:ℝ)/Real.log (M:ℝ) := by
  let C := Real.exp (4/3)*8*κ+1
  have hκ0 : 0<κ := by linarith
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop)
  filter_upwards [pratt_seed_sieve_endpoint_eventual,hLog.eventually_ge_atTop (κ*Real.log 2),
    hLog.eventually_ge_atTop 1] with M hEnd hL hL1
  intro d hd hInit
  let V := Real.log (M:ℝ)
  let t := V/κ
  change 1≤V at hL1
  have hV : 0<V := by linarith only [hL1]
  have ht : Real.log 2≤t := (le_div_iff₀ hκ0).mpr (by simpa only [mul_comm] using hL)
  have htM : 1952*t≤V := by
    have H := mul_le_mul_of_nonneg_right hκ (show 0≤t by positivity)
    have hEq : κ*t=V := by dsimp [t]; field_simp [hκ0.ne']
    exact H.trans_eq hEq
  have H := pratt_seed_one_class_multiplier_dyad M d t hd ht htM hInit
  have hE := hEnd.trans (div_le_div_of_nonneg_left (by positivity : (0:ℝ)≤M) hV
    (by nlinarith only [hL1,show 0≤V*(V-1) from mul_nonneg hV.le (sub_nonneg.mpr hL1)] : V≤V^2))
  have hId : (M:ℝ)*Real.exp (4/3)*(8/t)=(C-1)*(M:ℝ)/V := by
    dsimp [t,C]
    field_simp [hV.ne',hκ0.ne']
    ring
  rw [hId] at H
  apply H.trans
  have hEq : (C-1)*(M:ℝ)/V+(M:ℝ)/V=C*(M:ℝ)/V := by ring
  linarith only [hE,hEq]

#print axioms pratt_seed_small_multiplier_two_class_uniform
#print axioms pratt_seed_one_class_multiplier_uniform
end
end Pratt

