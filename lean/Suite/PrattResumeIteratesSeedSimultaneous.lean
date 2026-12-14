import Suite.PrattResumeIteratesSeedChoiceSuccess
import Suite.PrattResumeIteratesSeedFactorialDecay
import Suite.PrattResumeIteratesDyadicBV

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 5500000

def prattIteratesSeedSample (primeOnly : Bool) (M : ℕ) : Finset ℕ :=
  (Finset.Ioc M (2*M)).filter (fun n=>primeOnly=true→n.Prime)

def prattIteratesSeedClock (M : ℕ) : ℝ := Real.log (Real.log (M:ℝ))

def prattIteratesSeedModBound (δ : ℝ) (M : ℕ) : ℕ := ⌊Real.exp (δ*prattIteratesSeedClock M)⌋₊

def prattIteratesSeedDepthBound (D : ℝ) (M : ℕ) : ℕ := ⌊D*prattIteratesSeedClock M⌋₊

theorem pratt_iterates_seed_sample_card_lower (primeOnly : Bool) :
    ∃ c : ℝ,0<c ∧∀ᶠ M : ℕ in atTop,
      c*(M:ℝ)/Real.exp (prattIteratesSeedClock M)≤((prattIteratesSeedSample primeOnly M).card:ℝ) := by
  let c := min 1 (Real.log 4/12)
  have hc : 0<c := lt_min zero_lt_one (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  refine ⟨c,hc,?_⟩
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hNat
  filter_upwards [pratt_prime_dyad_count_elementary,eventually_ge_atTop (2:ℕ),hLog.eventually_ge_atTop (1:ℝ)]
    with M hD hM hL
  let L := Real.log (M:ℝ)
  change 1≤L at hL
  have hL0 : 0<L := by linarith
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hM2 : (2:ℝ)≤M := by exact_mod_cast hM
  have hClock : Real.exp (prattIteratesSeedClock M)=L := Real.exp_log hL0
  rw [hClock]
  cases primeOnly with
  | false =>
    have hS : (prattIteratesSeedSample false M).card=M := by
      simp [prattIteratesSeedSample,Nat.card_Ioc]
      omega
    rw [hS]
    apply (div_le_iff₀ hL0).mpr
    have hc1 : c ≤ 1 := min_le_left _ _
    simpa only [mul_comm L (M:ℝ)] using mul_le_mul_of_nonneg_right (hc1.trans hL) hM0.le
  | true =>
    have hS : prattIteratesSeedSample true M=prattSparsePrimeDyad M := by
      simp [prattIteratesSeedSample,prattSparsePrimeDyad]
    rw [hS]
    have hLL : Real.log (2*(M:ℝ))≤2*L := by
      rw [Real.log_mul (by norm_num) hM0.ne']
      unfold L
      linarith only [Real.log_le_log (show (0:ℝ)<2 by norm_num) hM2]
    have hL' : 0<Real.log (2*(M:ℝ)) := by apply Real.log_pos; linarith
    apply le_trans _ hD
    apply (div_le_div_iff₀ hL0 hL').mpr
    have H := mul_le_mul_of_nonneg_left hLL (show 0≤c*(M:ℝ) by positivity)
    have C := mul_le_mul_of_nonneg_right (min_le_right 1 (Real.log 4/12)) (show 0≤(M:ℝ)*L by positivity)
    linarith only [H,C]

/-- Actual simultaneous stripe-success probability in both source
dyads, given only a common BV modulus-error budget and the reciprocal
O(1) of unsuccessful prefixes at the genuine depths. The choices are
all d,J,index,k with dJ≤L^δ, k≤DT and k/T in the prescribed interval. -/
theorem pratt_iterates_seed_simultaneous_typical (primeOnly : Bool)
    (η δ D C : ℝ) (admitDepthRatio : ℝ → Prop) (hη : 0<η) (hη1 : η<1) (hδ : 0≤δ) (hD : 0≤D) (hC : 0≤C)
    (hBV : primeOnly=true → PrattIteratesDyadicBV)
    (hRecip : ∀ᶠ M : ℕ in atTop,
      let T := prattIteratesSeedClock M
      let P := prattIteratesSourceFactorBand η T
      ∀ e∈prattIteratesSeedChoices (prattIteratesSeedModBound δ M) (prattIteratesSeedDepthBound D M)
          (fun j => admitDepthRatio ((j:ℝ)/T)),
        ∑ p∈P \ prattIteratesSeedSuccesses (2*M) P e (if primeOnly then e.depth-1 else e.depth),1/(p:ℝ)≤C) :
    Tendsto (fun M : ℕ=>((prattIteratesSeedFailure (prattIteratesSeedSample primeOnly M)
      (2*M) (prattIteratesSeedModBound δ M) (prattIteratesSeedDepthBound D M)
      (fun j => admitDepthRatio ((j:ℝ)/prattIteratesSeedClock M))).card:ℝ)/
        ((prattIteratesSeedSample primeOnly M).card:ℝ)) atTop (𝓝 0) := by
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT : Tendsto prattIteratesSeedClock atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hNat)
  obtain ⟨c,hc,hSC⟩ := pratt_iterates_seed_sample_card_lower primeOnly
  let α := η/3
  have hα : 0<α := by positivity
  let B₀ := 3*δ+2
  let G := 16*(D+1)/c
  have hG : 0≤G := by positivity
  have hLim₁ : Tendsto (fun M : ℕ=>(81/η)*(prattIteratesSeedClock M)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp hT).const_mul (81/η)
  have hLim₂ : Tendsto (fun M : ℕ=>G*(Real.exp (B₀*prattIteratesSeedClock M)*
      C^⌊α*prattIteratesSeedClock M⌋₊/(⌊α*prattIteratesSeedClock M⌋₊.factorial:ℝ))) atTop (𝓝 0) := by
    have H := ((pratt_seed_factorial_log_power_decay α C B₀ hα hC (by unfold B₀; positivity)).comp hT).const_mul G
    simpa only [Function.comp_apply,mul_zero] using H
  have hLim := hLim₁.add hLim₂
  rw [zero_add] at hLim
  have hFew : ∀ᶠ M : ℕ in atTop,
      let T := prattIteratesSeedClock M
      let S := prattIteratesSeedSample primeOnly M
      let P := prattIteratesSourceFactorBand η T
      let f : ℕ→ℕ := if primeOnly then (fun n=>n-1) else id
      let k := ⌊α*T⌋₊
      ((S.filter (fun n=>(P.filter (fun p=>p∣f n)).card<k)).card:ℝ)≤
        81*(S.card:ℝ)/(η*T) := by
    cases primeOnly with
    | false =>
      filter_upwards [pratt_source_integer_few_count η hη hη1] with M H
      have hs : (prattIteratesSeedSample false M).card=M := by simp [prattIteratesSeedSample,Nat.card_Ioc]; omega
      simpa [prattSourceIntegerFew,prattFactorBandFew,prattFactorBandHits,prattIteratesSeedSample,
        prattIteratesSeedClock,α,div_mul_eq_mul_div,Nat.card_Ioc,show 2*M-M=M by omega] using H
    | true =>
      filter_upwards [pratt_source_shifted_prime_few_count_from_BV η hη hη1 (hBV rfl)] with M H
      simpa [prattSourceShiftedPrimeFew,prattSeedPrimeDyad,prattFactorBandFew,prattFactorBandHits,
        prattIteratesSeedSample,prattIteratesSeedClock,α,div_mul_eq_mul_div] using H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards [hFew,hRecip,hSC,hT.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2:ℕ)]
    with M hFewM hRecipM hSCM hT1 hM
  let T := prattIteratesSeedClock M
  let S := prattIteratesSeedSample primeOnly M
  let P := prattIteratesSourceFactorBand η T
  let f : ℕ→ℕ := if primeOnly then (fun n=>n-1) else id
  let k := ⌊α*T⌋₊
  let B := prattIteratesSeedModBound δ M
  let K := prattIteratesSeedDepthBound D M
  change 1≤T at hT1
  have hT0 : 0<T := by linarith
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hMS : 0<c*(M:ℝ)/Real.exp T := by positivity
  have hS0 : 0<(S.card:ℝ) := hMS.trans_le hSCM
  have hP (p : ℕ) (hp : p∈P) : p.Prime := ((pratt_iterates_source_factor_band_size M η hM).2 p hp).1
  have H := pratt_iterates_seed_failure_count primeOnly M (2*M) B K k P C (fun j => admitDepthRatio ((j:ℝ)/T)) (by omega) hC hP hRecipM
  change ((prattIteratesSeedFailure S (2*M) B K (fun j => admitDepthRatio ((j:ℝ)/T))).card:ℝ)≤
    ((S.filter (fun n=>(P.filter (fun p=>p∣f n)).card<k)).card:ℝ)+
      (((B+1)^3*(K+1):ℕ):ℝ)*(((2*M:ℕ):ℝ)*C^k/(k.factorial:ℝ)) at H
  apply (div_le_div_of_nonneg_right H hS0.le).trans
  rw [add_div]
  apply add_le_add
  · change ((S.filter (fun n=>(P.filter (fun p=>p∣f n)).card<k)).card:ℝ)/(S.card:ℝ)≤(81/η)*T⁻¹
    apply (div_le_iff₀ hS0).mpr
    exact hFewM.trans_eq (by field_simp [hη.ne',hT0.ne']; ring)
  · have hB : (B:ℝ)+1≤2*Real.exp (δ*T) := by
      have HB : (B:ℝ)≤Real.exp (δ*T) := Nat.floor_le (by positivity)
      have Ho := Real.one_le_exp (show 0≤δ*T by positivity)
      linarith
    have hK : (K:ℝ)+1≤(D+1)*Real.exp T := by
      have HK : (K:ℝ)≤D*T := Nat.floor_le (by positivity)
      have Hexp : T+1≤Real.exp T := by linarith [Real.add_one_le_exp T]
      have H₁ := mul_le_mul_of_nonneg_left (show T≤Real.exp T by linarith) hD
      linarith only [HK,Hexp,hT1,H₁]
    have hBK : (((B+1)^3*(K+1):ℕ):ℝ)≤8*(D+1)*Real.exp ((3*δ+1)*T) := by
      push_cast
      refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hB _) hK (by positivity) (by positivity)).trans_eq ?_
      rw [mul_pow,←Real.exp_nat_mul]
      push_cast
      have he : Real.exp ((3:ℝ)*(δ*T))*Real.exp T=Real.exp ((3*δ+1)*T) := by
        rw [←Real.exp_add]
        congr 1
        ring
      rw [←he]
      ring
    have hFac : 0≤(((2*M:ℕ):ℝ)*C^k/(k.factorial:ℝ)) := by positivity
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBK hFac) hS0.le).trans
    apply (div_le_div_of_nonneg_left (by positivity) hMS hSCM).trans_eq
    change (8*(D+1)*Real.exp ((3*δ+1)*T))*(((2*M:ℕ):ℝ)*C^k/(k.factorial:ℝ)) /
      (c*(M:ℝ)/Real.exp T)=G*(Real.exp (B₀*T)*C^k/(k.factorial:ℝ))
    have he : Real.exp ((3*δ+1)*T)*Real.exp T=Real.exp (B₀*T) := by
      unfold B₀
      rw [←Real.exp_add]
      congr 1
      ring
    rw [←he]
    unfold G
    push_cast
    field_simp [hc.ne',hM0.ne',(Real.exp_pos T).ne',(show ((k.factorial:ℕ):ℝ)≠0 by positivity)]
    <;> ring

#print axioms pratt_iterates_seed_simultaneous_typical
end
end Pratt

