import Suite.PrattResumeIteratesSeedDyadicBadSum
import Suite.PrattResumeIteratesSeedChoiceSuccess
import Suite.PrattResumeIteratesSourceFactorBand
import Suite.PrattResumeIteratesFactorBandPrime

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual half-open dyads intersecting the original closed source
candidate band suffice. The bad reciprocal mass is bounded by an
explicit constant, independently of T, choice, and depth. -/
theorem pratt_seed_source_bad_mass_from_outer_dyads
    (X j : ℕ) (e : PrattIteratesSeedChoice) (η T C : ℝ)
    (hT : 1≤T) (hη : η≤1) (hC : 0≤C)
    (hBad : ∀ N : ℕ,
      Real.exp (Real.exp ((1-η)*T))/2≤(N:ℝ) →
      (N:ℝ)≤Real.exp (Real.exp T/10) →
      ((((prattSeedPrimeDyad N).filter (fun p=>¬PrattIteratesSeedAt X e j p)).card):ℝ)≤
        C*(N:ℝ)/(T*Real.log (N:ℝ))) :
    let P := prattIteratesSourceFactorBand η T
    ∑ p∈P \ prattIteratesSeedSuccesses X P e j,1/(p:ℝ) ≤
      C*(2+Real.log (1+1/Real.log 2))/Real.log 2 := by
  dsimp only
  let P := prattIteratesSourceFactorBand η T
  let B := P \ prattIteratesSeedSuccesses X P e j
  let L := Real.exp T
  let l := Real.log 2
  let b := ⌊L/l⌋₊ + 1
  have hl : 0<l := Real.log_pos (by norm_num)
  have hT0 : 0<T := by linarith
  have hL1 : 1≤L := Real.one_le_exp hT0.le
  have hb : 0<b := by dsimp [b]; omega
  have hBE : L/l < (b:ℝ) := by
    have H := Nat.lt_floor_add_one (L/l)
    simpa only [b,Nat.cast_add,Nat.cast_one] using H
  have hP (p : ℕ) (hp : p∈B) :
      p.Prime ∧ Real.exp (Real.exp ((1-η)*T))≤(p:ℝ) ∧ (p:ℝ)≤Real.exp (L/10) := by
    exact (pratt_iterates_factor_band_mem _ _ p).mp (Finset.mem_sdiff.mp hp).1
  have hpBig (p : ℕ) (hp : p∈B) : 3≤p := by
    have hE : 1≤Real.exp ((1-η)*T) := Real.one_le_exp (mul_nonneg (by linarith) hT0.le)
    have hEq : (2:ℝ)<Real.exp 1 := by
      have H := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)
      rw [←Real.exp_log (show (0:ℝ)<2 by norm_num), Real.exp_lt_exp]
      linarith only [H]
    have H := hEq.trans_le ((Real.exp_le_exp.mpr hE).trans (hP p hp).2.1)
    exact Nat.succ_le_of_lt (by exact_mod_cast H)
  have hbCast : Real.exp L≤((2^b:ℕ):ℝ) := by
    rw [show ((2^b:ℕ):ℝ)=Real.exp ((b:ℝ)*l) by push_cast; rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.mpr ((div_lt_iff₀ hl).mp hBE).le
  have hBound (p : ℕ) (hp : p∈B) : p≤2^(b+1) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide) (by omega : b≤b+1))
    exact_mod_cast ((hP p hp).2.2.trans ((Real.exp_le_exp.mpr (by linarith)).trans hbCast))
  have hCounts (i : ℕ) (_ : i∈Finset.Icc 1 b) :
      ((((B.filter (fun p=>2^i<p ∧ p≤2*2^i)).card)):ℝ)≤
        C*((2^i:ℕ):ℝ)/(T*Real.log ((2^i:ℕ):ℝ)) := by
    let Q := B.filter (fun p=>2^i<p ∧ p≤2*2^i)
    by_cases hQ : Q.Nonempty
    · obtain ⟨p,hp⟩ := hQ
      obtain ⟨hpB,hp₁,hp₂⟩ := Finset.mem_filter.mp hp
      have hN₁ : Real.exp (Real.exp ((1-η)*T))/2≤((2^i:ℕ):ℝ) := by
        apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        have H : (p:ℝ)≤2*((2^i:ℕ):ℝ) := by exact_mod_cast hp₂
        exact (hP p hpB).2.1.trans (by simpa only [mul_comm] using H)
      have hN₂ : ((2^i:ℕ):ℝ)≤Real.exp (L/10) :=
        (show ((2^i:ℕ):ℝ)≤(p:ℝ) by exact_mod_cast hp₁.le).trans (hP p hpB).2.2
      apply le_trans _ (hBad (2^i) hN₁ hN₂)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hqB,hq₁,hq₂⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP,hqNot⟩ := Finset.mem_sdiff.mp hqB
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq₁,hq₂⟩,
        (hP q hqB).1⟩,fun h=>hqNot (Finset.mem_filter.mpr ⟨hqP,h⟩)⟩
    · have h0 : Q=∅ := Finset.not_nonempty_iff_eq_empty.mp hQ
      change (Q.card:ℝ)≤_
      rw [h0]
      simp only [Finset.card_empty,Nat.cast_zero]
      exact div_nonneg (by positivity) (mul_nonneg hT0.le (Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt (show 0<(2:ℕ)^i by positivity)))))
  have H := pratt_seed_dyadic_bad_reciprocal B b T C hT0 hC hb
    (fun p hp=>⟨hpBig p hp,hBound p hp⟩) hCounts
  apply H.trans
  have hBC : (b:ℝ)≤(1+1/l)*L := by
    have H := Nat.floor_le (show 0≤L/l by positivity)
    dsimp [b]
    push_cast
    linarith only [H,hL1,show L/l=(1/l)*L by ring]
  have hlog := Real.log_le_log (by exact_mod_cast hb : (0:ℝ)<(b:ℝ)) hBC
  rw [Real.log_mul (by positivity : 1+1/l≠0) (by positivity : L≠0),Real.log_exp] at hlog
  have hC' : 0≤Real.log (1+1/l) := Real.log_nonneg (by linarith only [show 0≤1/l by positivity])
  apply (div_le_div_iff₀ (by positivity : 0<T*l) hl).mpr
  have H := mul_le_mul_of_nonneg_left hlog (show 0≤C*l by positivity)
  have H' := mul_nonneg (mul_nonneg (show 0≤C*l by positivity) (sub_nonneg.mpr hT)) (show 0≤1+Real.log (1+1/l) by positivity)
  nlinarith only [H,H']

#print axioms pratt_seed_source_bad_mass_from_outer_dyads
end
end Pratt

