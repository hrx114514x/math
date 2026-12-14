import Suite.PrattResumeIteratesSeedSuccessorEnvelopes

namespace Pratt
open Filter Classical
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 7000000

def prattSeedCompanionDyadIndicator (P : ℕ) (p : ℕ) : ℝ :=
  if p∈prattSeedPrimeDyad P then 1 else 0

/-- The genuine upper suffix envelope for the whole-path upper
bound. For safety it even permits the broader first cut q≤p^θ at
the terminal edge; eventually this lies inside P^((1+θ)/2). -/
theorem pratt_seed_companion_broad_suffix (θ b : ℝ)
    (hθ : 0<θ) (hθ1 : θ<1) (hb : 0<b) :
    ∃ C : ℝ,1≤C ∧∀ᶠ P : ℕ in atTop,
      ∀ k : ℕ, ∀ q∈prattSpreadAllPrimes P,(P:ℝ)^b≤(q:ℝ) →
        ((prattFixedSpreadLift P θ)^[k+1] (prattSeedCompanionDyadIndicator P)) q≤
          C^(k+1)*((P:ℝ)/Real.log (P:ℝ))/(q:ℝ) := by
  let α := (1+θ)/2
  let β := α-θ
  have hα : 0<α := by dsimp [α]; linarith
  have hα1 : α<1 := by dsimp [α]; linarith
  have hβ : 0<β := by dsimp [β,α]; linarith
  obtain ⟨Cθ,hCθ,hRows⟩ := pratt_seed_companion_true_successor_rows θ b hθ hθ1 hb
  obtain ⟨Cα,hCα,hCols⟩ := pratt_seed_companion_true_successor_rows α b hα hα1 hb
  let C := max 1 (max Cθ Cα)
  have hC : 1≤C := le_max_left _ _
  have hC0 : 0≤C := zero_le_one.trans hC
  have hCt : Cθ≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hCa : Cα≤C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  have hNat : Tendsto (fun P : ℕ=>(P:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := (tendsto_rpow_atTop hβ).comp hNat
  filter_upwards [hRows,hCols,hL.eventually_ge_atTop ((2:ℝ)^θ),eventually_ge_atTop (2:ℕ)]
    with P hR hT hLarge hP
  have hP0 : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have hV : 0<Real.log (P:ℝ) := Real.log_pos (by exact_mod_cast (show 1<P by omega))
  change (2:ℝ)^θ≤(P:ℝ)^β at hLarge
  have hCut : (2*(P:ℝ))^θ≤(P:ℝ)^α := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hP0.le,show α=β+θ by dsimp only [β]; ring,
      Real.rpow_add hP0]
    exact mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hP0.le _)
  have hBase (q : ℕ) (hq : q∈prattSpreadAllPrimes P) (hqS : (P:ℝ)^b≤(q:ℝ)) :
      prattFixedSpreadLift P θ (prattSeedCompanionDyadIndicator P) q≤
        prattSeedCompanionTopLift P α q := by
    let D := (prattSpreadAllPrimes P).filter (fun p : ℕ=>
      (q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ) ∧ p∈prattSeedPrimeDyad P)
    have hF :
      prattFixedSpreadLift P θ (prattSeedCompanionDyadIndicator P) q=(D.card:ℝ) := by
      unfold prattFixedSpreadLift
      have H : (∑ p∈prattSpreadAllPrimes P,
        if q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ then
          prattSeedCompanionDyadIndicator P p else 0)=
        ∑ p∈prattSpreadAllPrimes P,
          if (q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ) ∧ p∈prattSeedPrimeDyad P then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        unfold prattSeedCompanionDyadIndicator
        split_ifs <;> simp_all
      rw [H,←Finset.sum_filter]
      simp [D]
    rw [hF]
    unfold prattSeedCompanionTopLift
    by_cases H : (q:ℝ)≤(P:ℝ)^α
    · rw [if_pos H,←pratt_factor_band_prime_shift_count P q (Finset.mem_filter.mp hq).2.two_le]
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpU,⟨hqD,hSpread⟩,hpD⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpD,(Nat.mem_primeFactors.mp hqD).2.1⟩
    · rw [if_neg H]
      have hEmpty : D=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
        intro p hp
        obtain ⟨hpU,⟨hqD,hSpread⟩,hpD⟩ := Finset.mem_filter.mp hp
        have hpI := (Finset.mem_filter.mp hpD).1
        have hpHigh : (p:ℝ)≤2*(P:ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hpI).2
        exact H (hSpread.trans ((Real.rpow_le_rpow (by positivity) hpHigh hθ.le).trans hCut)))
      simp [hEmpty]
  intro k
  induction k with
  | zero =>
    intro q hq hqS
    rw [Nat.zero_add,pow_one,Function.iterate_one]
    have H := (hBase q hq hqS).trans (hT.2 q hq hqS)
    have H' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCa hP0.le)
      (show 0≤(q:ℝ)*Real.log (P:ℝ) by positivity)
    refine (H.trans H').trans_eq ?_
    ring
  | succ k ih =>
    intro q hq hqS
    rw [show k+1+1=(k+1)+1 by omega,Function.iterate_succ_apply']
    unfold prattFixedSpreadLift
    let E := C^(k+1)*((P:ℝ)/Real.log (P:ℝ))
    have hE : 0≤E := by dsimp [E]; positivity
    have hOne (p : ℕ) (hp : p∈prattSpreadAllPrimes P) :
        (if q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ then
          ((prattFixedSpreadLift P θ)^[k+1] (prattSeedCompanionDyadIndicator P)) p else 0)≤
        E*(if q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ then 1/(p:ℝ) else 0) := by
      split_ifs with h
      · have hpq : q≤p := (Nat.le_of_mem_primeFactors h.1).trans (Nat.sub_le p 1)
        simpa only [E,mul_one_div] using ih p hp (hqS.trans (by exact_mod_cast hpq))
      · simp
    apply (Finset.sum_le_sum hOne).trans
    rw [←Finset.mul_sum]
    have hRec := (hR.1 q hq hqS).trans (div_le_div_of_nonneg_right hCt (by positivity : (0:ℝ)≤q))
    apply (mul_le_mul_of_nonneg_left hRec hE).trans_eq
    dsimp [E]
    rw [pow_succ]
    ring

/-- Genuine suffix weights remain nonnegative at every iteration. -/
theorem pratt_seed_companion_suffix_nonnegative (P : ℕ) (θ : ℝ) (k q : ℕ) :
    0≤((prattFixedSpreadLift P θ)^[k] (prattSeedCompanionDyadIndicator P)) q := by
  induction k generalizing q with
  | zero =>
    rw [Function.iterate_zero_apply]
    unfold prattSeedCompanionDyadIndicator
    split_ifs <;> norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    unfold prattFixedSpreadLift
    apply Finset.sum_nonneg
    intro p hp
    split_ifs
    · exact ih _
    · exact le_rfl

#print axioms pratt_seed_companion_broad_suffix
end
end Pratt

