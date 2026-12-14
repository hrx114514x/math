import Suite.PrattResumeIteratesSourceFactorFew

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Literal aggregate Bombieri–Vinogradov dyadic estimate as cited
by the source proof; the moduli, progression, and reference prime
count are actual, and this input is separate from literal hypothesis P. -/
def PrattIteratesDyadicBV : Prop :=
  ∀ A : ℝ,0<A → ∃ C : ℝ,0≤C ∧ ∀ᶠ M : ℕ in atTop,
    prattSeedBVBudget M ⌊(M:ℝ)^(1/4:ℝ)⌋₊≤C*(M:ℝ)/(Real.log (M:ℝ))^A

theorem pratt_seed_prime_dyad_eq_sparse (M : ℕ) :
    prattSeedPrimeDyad M=prattSparsePrimeDyad M := by
  simp [prattSeedPrimeDyad,prattSparsePrimeDyad]

theorem pratt_iterates_bv_eventual_sample_budget (hBV : PrattIteratesDyadicBV) :
    ∀ᶠ M : ℕ in atTop,
    prattSeedBVBudget M ⌊(M:ℝ)^(1/4:ℝ)⌋₊≤((prattSeedPrimeDyad M).card:ℝ) := by
  obtain ⟨C,hC,H⟩ := hBV 3 (by norm_num)
  let c : ℝ := Real.log 4/6
  have hc : 0<c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hNat
  filter_upwards [H,pratt_prime_dyad_count_elementary,eventually_ge_atTop (2:ℕ),
    hLog.eventually_ge_atTop (max 1 (2*C/c))] with M hB hDensity hM hbig
  let L := Real.log (M:ℝ)
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hM2 : (2:ℝ)≤M := by exact_mod_cast hM
  change max 1 (2*C/c)≤L at hbig
  have hL1 : 1≤L := (le_max_left _ _).trans hbig
  have hL0 : 0<L := by linarith
  have hLL : Real.log (2*(M:ℝ))≤2*L := by
    rw [Real.log_mul (by norm_num) hM0.ne']
    unfold L
    linarith only [Real.log_le_log (show (0:ℝ)<2 by norm_num) hM2]
  have hLL0 : 0<Real.log (2*(M:ℝ)) := by apply Real.log_pos; linarith
  have HC : 2*C≤c*L^2 := by
    have H := (div_le_iff₀ hc).mp ((le_max_right 1 (2*C/c)).trans hbig)
    have H' : L≤L^2 := by nlinarith only [mul_nonneg (show 0≤L-1 by linarith) hL0.le]
    exact H.trans (by simpa only [mul_comm L] using mul_le_mul_of_nonneg_left H' hc.le)
  rw [←pratt_seed_prime_dyad_eq_sparse] at hDensity
  change _≤((prattSeedPrimeDyad M).card:ℝ)
  rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hB
  apply hB.trans
  change C*(M:ℝ)/L^3≤_
  apply le_trans _ (show c*(M:ℝ)/Real.log (2*(M:ℝ))≤_ from hDensity)
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hLL0 hLL)
  apply (div_le_div_iff₀ (by positivity : 0<L^3) (by positivity : 0<2*L)).mpr
  have Hmul := mul_le_mul_of_nonneg_right HC (show 0≤(M:ℝ)*L by positivity)
  linarith only [Hmul]

theorem pratt_source_shifted_prime_few_count_from_BV (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (hBV : PrattIteratesDyadicBV) :
    ∀ᶠ M : ℕ in atTop,
    (prattSourceShiftedPrimeFew M η).card≤
      81*((prattSeedPrimeDyad M).card:ℝ)/(η*Real.log (Real.log (M:ℝ))) :=
  pratt_source_shifted_prime_few_count η hη hη1 (pratt_iterates_bv_eventual_sample_budget hBV)

#print axioms pratt_source_shifted_prime_few_count_from_BV
end
end Pratt

