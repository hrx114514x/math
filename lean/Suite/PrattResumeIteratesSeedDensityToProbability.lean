import Suite.PrattResumeIteratesSeedInnerAssembly
import Suite.PrattResumeIteratesSeedOuterBadMass
import Suite.PrattResumeIteratesSeedSimultaneous

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 6500000

/-- The clipped part of the manuscript's literal dyadic induction
count needed for amplification. The left-hand side is a count, not
a reciprocal mass or a probability. Ambient scale remains fixed when
scanning all nested dyads. -/
def PrattIteratesCappedDyadDensity (η δ D : ℝ) (admitDepthRatio : ℝ → Prop) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop,
    let T := prattIteratesSeedClock A
    ∀ e∈prattIteratesSeedChoices (prattIteratesSeedModBound δ A) (prattIteratesSeedDepthBound D A)
        (fun k=>admitDepthRatio ((k:ℝ)/T)),
    ∀ r : ℕ, 1≤r → r≤2 →
    ∀ i : ℕ, Real.exp (Real.exp ((1-2*η)*T)) ≤ ((2^i:ℕ):ℝ) →
      ((2^(i+1):ℕ):ℝ) ≤ Real.exp (Real.exp T/10) →
      c*((2^i:ℕ):ℝ)/Real.log ((2^i:ℕ):ℝ)≤
        ((((prattSeedPrimeDyad (2^i)).filter
          (fun q=>PrattIteratesSeedAt (2*A) e (e.depth-r) q)).card):ℝ)

/-- The actual source simultaneous stripe conclusion, in either
source dyad, from literal BV and its capped local, preceding-depth
dyad induction. The failed-prefix O(1) hypothesis is eliminated. -/
theorem pratt_iterates_seed_from_capped_dyad_density (primeOnly : Bool)
    (η δ D a : ℝ) (hη : 0<η) (hη' : η<1/6) (hδ : 0≤δ) (hD : 0≤D) (ha : 0<a)
    (admitDepthRatio : ℝ → Prop) (haI : ∀ x, admitDepthRatio x → a<x)
    (hBV : PrattIteratesDyadicBV)
    (hLocal : PrattIteratesCappedDyadDensity η δ D admitDepthRatio) :
    Tendsto (fun A : ℕ=>((prattIteratesSeedFailure (prattIteratesSeedSample primeOnly A)
      (2*A) (prattIteratesSeedModBound δ A) (prattIteratesSeedDepthBound D A)
      (fun k=>admitDepthRatio ((k:ℝ)/prattIteratesSeedClock A))).card:ℝ)/
        ((prattIteratesSeedSample primeOnly A).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨c,hc,hLoc⟩ := hLocal
  let g := c*η/(4*Real.log 2)
  let C := 20*Real.log 4/g
  let F := C*(2+Real.log (1+1/Real.log 2))/Real.log 2
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hg : 0<g := by dsimp [g]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hF : 0≤F := by
    have h : 0≤Real.log (1+1/Real.log 2) := Real.log_nonneg (by linarith only [show 0≤1/Real.log 2 by positivity])
    dsimp [F]
    positivity
  apply pratt_iterates_seed_simultaneous_typical primeOnly η δ D F admitDepthRatio hη
    (by linarith) hδ hD hF (fun _=>hBV)
  have hT : Tendsto prattIteratesSeedClock atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀,hBV₀⟩ := eventually_atTop.mp (pratt_iterates_bv_eventual_sample_budget hBV)
  let N₁ := max 2 N₀
  have hP : Tendsto (fun A : ℕ=>Real.exp (Real.exp ((1-η)*prattIteratesSeedClock A))/2) atTop atTop := by
    have H := Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp
      (hT.const_mul_atTop (show 0<1-η by linarith)))
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_comm] using
      H.const_mul_atTop (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
  filter_upwards [hLoc,hT.eventually_ge_atTop 1,
    (hT.const_mul_atTop ha).eventually_ge_atTop 2,
    (hT.const_mul_atTop hη).eventually_ge_atTop (2*Real.log 80),
    (hT.const_mul_atTop hg).eventually_ge_atTop 2,
    hP.eventually_ge_atTop (N₁:ℝ)] with A hLocA hT1 haT hBig hgT hNL
  dsimp only
  intro e he
  let T := prattIteratesSeedClock A
  let j := if primeOnly then e.depth-1 else e.depth
  change 1≤T at hT1
  have hT0 : 0<T := by linarith
  have he' := (pratt_iterates_seed_choices_mem _ _ _ e).mp he
  have hK : a*T < (e.depth:ℝ) := (lt_div_iff₀ hT0).mp (haI _ he'.2.2.2.2.2.2)
  have hE : 2≤e.depth := by exact_mod_cast (show (2:ℝ)≤(e.depth:ℝ) by linarith only [hK,haT])
  have hE' : 3≤e.depth :=
    Nat.succ_le_of_lt (by exact_mod_cast (show (2:ℝ)<(e.depth:ℝ) by linarith only [hK,haT]))
  have hj : 2≤j := by cases primeOnly <;> simp [j] <;> omega
  change (∑ p∈prattIteratesSourceFactorBand η T \
    prattIteratesSeedSuccesses (2*A) (prattIteratesSourceFactorBand η T) e j,1/(p:ℝ))≤F
  apply pratt_seed_source_bad_mass_from_outer_dyads (2*A) j e η T C hT1 (by linarith) hC
  intro N hNlo hNhi
  have hNN : N₁≤N := by exact_mod_cast (show (N₁:ℝ)≤(N:ℝ) from hNL.trans hNlo)
  have hN₂ : 2≤N := (le_max_left _ _).trans hNN
  have hBN := hBV₀ N ((le_max_right _ _).trans hNN)
  have hEnough : 2≤c*η*T/(4*Real.log 2) := by
    have H : g*T=c*η*T/(4*Real.log 2) := by dsimp [g]; ring
    exact (show 2≤g*T from hgT).trans_eq H
  have H := pratt_seed_source_inner_density_to_next_failure (2*A) N j e η T c hN₂ hj hη.le
    (by linarith) hT0.le hBig hNlo hc.le hEnough hBN ?_
  · apply H.trans_eq
    have hNlog : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
    change 20*((N:ℝ)*Real.log 4/Real.log (N:ℝ))/(c*η*T/(4*Real.log 2))=
      C*(N:ℝ)/(T*Real.log (N:ℝ))
    unfold C g
    field_simp [hc.ne',hη.ne',hT0.ne',hl.ne',hNlog.ne']
    <;> ring
  · dsimp only
    intro i hi
    have R := pratt_seed_source_inner_band_rounding N η T hη.le (by linarith) hT0.le hBig hNlo
    obtain ⟨a0,b0⟩ := Finset.mem_Ico.mp hi
    have hEnd := R.2.2.2 i a0 b0
    have hEN : Real.exp (Real.log (N:ℝ)/10)≤Real.exp (Real.exp T/10) := by
      have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
      have HN := Real.log_le_log hNp hNhi
      rw [Real.log_exp] at HN
      exact Real.exp_le_exp.mpr (by linarith only [HN,Real.exp_pos T])
    cases primeOnly with
    | false =>
      exact hLocA e he 1 (by norm_num) (by norm_num) i hEnd.1 (hEnd.2.trans hEN)
    | true =>
      have H2 := hLocA e he 2 (by norm_num) (by norm_num) i hEnd.1 (hEnd.2.trans hEN)
      simpa only [j,if_true,show e.depth-1-1=e.depth-2 by omega] using H2

#print axioms pratt_iterates_seed_from_capped_dyad_density
end
end Pratt

