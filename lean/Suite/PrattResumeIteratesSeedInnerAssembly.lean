import Suite.PrattResumeIteratesSeedPrefix
import Suite.PrattResumeIteratesSeedPrimeUpper
import Suite.PrattResumeIteratesSeedFullDyads
import Suite.PrattResumeIteratesSeedFullDyadRounding
import Suite.PrattResumeIteratesFactorBandMass

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Source next-depth loss from its original capped local count.
The genuine cropped preceding-depth q-band has lower endpoint
exp(L^(1−2η)) and upper endpoint M^(1/10). Its distinct q and qr
are verified to lie in the literal quarter-power BV budget. -/
theorem pratt_seed_source_inner_density_to_next_failure
    (X M j : ℕ) (e : PrattIteratesSeedChoice) (η T c : ℝ)
    (hM2 : 2≤M) (hj : 2≤j) (hη : 0≤η) (hη' : η≤1/2) (hT : 0≤T)
    (hBig : 2*Real.log 80≤η*T) (hM : Real.exp (Real.exp ((1-η)*T))/2≤(M:ℝ))
    (hc : 0≤c) (hEnough : 2≤c*η*T/(4*Real.log 2))
    (hBV : prattSeedBVBudget M ⌊(M:ℝ)^(1/4:ℝ)⌋₊≤((prattSeedPrimeDyad M).card:ℝ))
    (hDensity :
      let a := ⌈Real.exp ((1-2*η)*T)/Real.log 2⌉₊
      let b := ⌊(Real.log (M:ℝ)/10)/Real.log 2⌋₊
      ∀ i∈Finset.Ico a b, c*((2^i:ℕ):ℝ)/Real.log ((2^i:ℕ):ℝ) ≤
       ((((prattSeedPrimeDyad (2^i)).filter (fun q=>PrattIteratesSeedAt X e (j-1) q)).card):ℝ)) :
    ((((prattSeedPrimeDyad M).filter (fun p=>¬PrattIteratesSeedAt X e j p)).card):ℝ)≤
      20*((M:ℝ)*Real.log 4/Real.log (M:ℝ))/(c*η*T/(4*Real.log 2)) := by
  let u := Real.exp ((1-2*η)*T)
  let v := Real.log (M:ℝ)/10
  let a := ⌈u/Real.log 2⌉₊
  let b := ⌊v/Real.log 2⌋₊
  let G := prattIteratesSeedSuccesses X (prattIteratesFactorBand u v) e (j-1)
  let D := ⌊(M:ℝ)^(1/4:ℝ)⌋₊
  have hS (q : ℕ) (hq : q∈G) : q.Prime ∧ ((q:ℝ)≤Real.exp v) :=
    have H := (pratt_iterates_factor_band_mem u v q).mp (Finset.mem_filter.mp hq).1
    ⟨H.1,H.2.2⟩
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hML : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤M by omega))
  have hv : 0≤v := by dsimp [v]; positivity
  have hD (q : ℕ) (hq : q∈G) : q≤D := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    apply (hS q hq).2.trans
    rw [Real.rpow_def_of_pos hM0,Real.exp_le_exp]
    dsimp [v]
    nlinarith only [hML]
  have hDD (q : ℕ) (hq : q∈G) (r : ℕ) (hr : r∈G) (_ : q≠r) : q*r≤D := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    rw [Nat.cast_mul]
    apply (mul_le_mul (hS q hq).2 (hS r hr).2 (by positivity) (by positivity)).trans
    rw [←Real.exp_add,Real.rpow_def_of_pos hM0,Real.exp_le_exp]
    dsimp [v]
    nlinarith only [hML]
  obtain ⟨ha,hab,hWidth,hEnds⟩ := pratt_seed_source_inner_band_rounding M η T hη hη' hT hBig hM
  have hCnt (i : ℕ) (hi : i∈Finset.Ico a b) :
      c*((2^i:ℕ):ℝ)/Real.log ((2^i:ℕ):ℝ)≤
      ((G.filter (fun q=>2^i<q ∧ q≤2^(i+1))).card:ℝ) := by
    have hEnd := hEnds i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
    apply (hDensity i hi).trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hqS,hqSucc⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqI,hqP⟩ := Finset.mem_filter.mp hqS
    obtain ⟨hLo,hHi⟩ := Finset.mem_Ioc.mp hqI
    have hHi' : q≤2^(i+1) := by simpa [pow_succ,mul_comm] using hHi
    have hQ : q∈prattIteratesFactorBand u v :=
      (pratt_iterates_factor_band_mem u v q).mpr
        ⟨hqP,hEnd.1.trans (by exact_mod_cast hLo.le),(show (q:ℝ)≤((2^(i+1):ℕ):ℝ) by exact_mod_cast hHi').trans hEnd.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hQ,hqSucc⟩,hLo,hHi'⟩
  have hMass : c*η*T/(4*Real.log 2) ≤ ∑ q∈G,1/(q:ℝ) := by
    apply le_trans _ (pratt_seed_successful_full_dyads_reciprocal a b G c ha hab hc hCnt)
    have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
    apply (div_le_div_iff₀ (by positivity : 0<4*Real.log 2) (by positivity : 0<2*Real.log 2)).mpr
    have H := mul_le_mul_of_nonneg_left hWidth (show 0≤(4*Real.log 2)*c by positivity)
    nlinarith only [H]
  have H := pratt_seed_prefix_unsuccessful_prime_dyad X M D j e G 1 (c*η*T/(4*Real.log 2))
    hj (fun q hq=>(hS q hq).1) (fun q hq=>(Finset.mem_filter.mp hq).2)
    hD hDD hBV (by simpa only [one_mul] using hEnough) (by simpa only [one_mul] using hMass)
  rw [one_mul] at H
  exact H.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pratt_seed_prime_dyad_upper M hM2) (by norm_num)) (by linarith only [hEnough]))

#print axioms pratt_seed_source_inner_density_to_next_failure
end
end Pratt

