import Suite.PrattResumeIteratesSeedPrimeAPRaw
import Suite.PrattResumeIteratesSeedWeightedLedger

namespace Pratt
open Filter Classical
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 7500000

def prattSeedCompanionTopLift (P : ℕ) (θ : ℝ) (q : ℕ) : ℝ :=
  if (q:ℝ)≤(P:ℝ)^θ then (prattSeedDyadicAPCount P q:ℝ) else 0

/-- Exact source companion upper row envelopes for real prime
paths: interior reciprocal successors and true q≤P^θ terminal AP. -/
theorem pratt_seed_companion_true_successor_rows (θ b : ℝ)
    (hθ : 0<θ) (hθ1 : θ<1) (hb : 0<b) :
    ∃ C : ℝ,0<C ∧∀ᶠ P : ℕ in atTop,
      (∀ q∈prattSpreadAllPrimes P,(P:ℝ)^b≤(q:ℝ) →
        (∑ p∈prattSpreadAllPrimes P,
          if q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ then 1/(p:ℝ) else 0)≤C/(q:ℝ)) ∧
      (∀ q∈prattSpreadAllPrimes P,(P:ℝ)^b≤(q:ℝ) →
        prattSeedCompanionTopLift P θ q≤C*(P:ℝ)/((q:ℝ)*Real.log (P:ℝ))) := by
  obtain ⟨K,hK,hRaw⟩ := pratt_seed_companion_prime_successor_raw_rows
  let σ := 1/θ-1
  let ξ := b*σ/2
  let ψ := (1-θ)/2
  let C := max (K/ξ) (K/ψ)
  have hσ : 0<σ := by
    dsimp [σ]
    have H : (1:ℝ)<1/θ := (lt_div_iff₀ hθ).mpr (by simpa only [one_mul] using hθ1)
    linarith only [H]
  have hξ : 0<ξ := by dsimp [ξ]; positivity
  have hψ : 0<ψ := by dsimp [ψ]; linarith
  have hC : 0<C := (div_pos hK hξ).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  have hNat : Tendsto (fun P : ℕ=>(P:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hTop := (tendsto_rpow_atTop hψ).comp hNat
  have hInt := (tendsto_rpow_atTop hξ).comp hNat
  filter_upwards [hRaw ξ hξ,hRaw ψ hψ,hTop.eventually_ge_atTop 2,
    hInt.eventually_ge_atTop 2,eventually_ge_atTop (2:ℕ)] with P hR hT hPψ hPξ hP2
  have hP1 : (1:ℝ)<P := by exact_mod_cast (show 1<P by omega)
  have hP0 : (0:ℝ)<P := zero_lt_one.trans hP1
  have hV : 0<Real.log (P:ℝ) := Real.log_pos hP1
  have hP2' : (2:ℝ)≤P := by exact_mod_cast hP2
  have hPψ' : 2≤(P:ℝ)^ψ := hPψ
  have hPξ' : 2≤(P:ℝ)^ξ := hPξ
  constructor
  · intro q hq hqS
    let Q := (prattSpreadAllPrimes P).filter
      (fun p : ℕ=>q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ)
    have hqP := (Finset.mem_filter.mp hq).2
    have hq0 : (0:ℝ)<q := by exact_mod_cast hqP.pos
    rw [←Finset.sum_filter]
    apply (hR q Q hqP ?_).2.trans
    · have hEq : K/((q:ℝ)*ξ)=(K/ξ)/(q:ℝ) := by
        rw [div_div,mul_comm ξ (q:ℝ)]
      rw [hEq]
      exact div_le_div_of_nonneg_right (le_max_left _ _) hq0.le
    · intro r hr
      obtain ⟨hrU,hqr,hSpread⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrI,hrP⟩ := Finset.mem_filter.mp hrU
      have hrN := (Finset.mem_Icc.mp hrI).2
      have hr0 : (0:ℝ)<r := by exact_mod_cast hrP.pos
      have H := Real.rpow_le_rpow hq0.le hSpread (show 0≤1/θ by positivity)
      have hPow : θ*(1/θ)=1 := by field_simp [hθ.ne']
      rw [←Real.rpow_mul hr0.le,hPow,Real.rpow_one] at H
      have H' := Real.rpow_le_rpow (Real.rpow_nonneg hP0.le _) hqS hσ.le
      have hPow₂ : b*σ=ξ+ξ := by dsimp [ξ]; ring
      rw [←Real.rpow_mul hP0.le,hPow₂,Real.rpow_add hP0] at H'
      have hPow₃ : (q:ℝ)^ (1/θ) = (q:ℝ)*(q:ℝ)^σ := by
        rw [show 1/θ=1+σ by dsimp [σ]; ring,Real.rpow_add hq0,Real.rpow_one]
      rw [hPow₃] at H
      have hB := mul_le_mul_of_nonneg_left H' hq0.le
      have H₀ := mul_le_mul_of_nonneg_left hPξ' (show 0≤(q:ℝ)*(P:ℝ)^ξ by positivity)
      have hq1 : (1:ℝ)≤q := by exact_mod_cast hqP.one_lt.le
      have H₁ := mul_le_mul hq1 hPξ' (by norm_num) hq0.le
      exact ⟨hrP,(Nat.mem_primeFactors.mp hqr).2.1,hrN,by nlinarith only [H,hB,H₀,H₁]⟩
  · intro q hq hqS
    let Q := (prattSeedPrimeDyad P).filter (fun p=>p%q=1)
    have hqP := (Finset.mem_filter.mp hq).2
    have hq0 : (0:ℝ)<q := by exact_mod_cast hqP.pos
    unfold prattSeedCompanionTopLift
    by_cases H : (q:ℝ)≤(P:ℝ)^θ
    · rw [if_pos H]
      change (Q.card:ℝ)≤_
      apply (hT q Q hqP ?_).1.trans
      · have hEq : K*(P:ℝ)/((q:ℝ)*ψ*Real.log (P:ℝ))=
          (K/ψ)*(P:ℝ)/((q:ℝ)*Real.log (P:ℝ)) := by ring
        rw [hEq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hP0.le) (by positivity)
      · intro r hr
        obtain ⟨hrS,hMod⟩ := Finset.mem_filter.mp hr
        obtain ⟨hrI,hrP⟩ := Finset.mem_filter.mp hrS
        obtain ⟨hrL,hrU⟩ := Finset.mem_Ioc.mp hrI
        have hrL' : (P:ℝ)<r := by exact_mod_cast hrL
        have hNat' : q∣r-1 := by
          have hRel := Nat.mod_add_div r q
          rw [hMod] at hRel
          exact ⟨r/q, by omega⟩
        have hExp : θ+ψ+ψ=1 := by dsimp [ψ]; ring
        have he : (P:ℝ)^θ*(P:ℝ)^ψ*(P:ℝ)^ψ=P := by
          rw [←Real.rpow_add hP0,←Real.rpow_add hP0,hExp,Real.rpow_one]
        have H₁ := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hP0.le ψ)
        have H₂ := mul_le_mul_of_nonneg_left hPψ' (show 0≤(P:ℝ)^θ*(P:ℝ)^ψ by positivity)
        exact ⟨hrP,hNat',hrU,by nlinarith only [H₁,H₂,hrL',hP2',he]⟩
    · rw [if_neg H]
      positivity

#print axioms pratt_seed_companion_true_successor_rows
theorem pratt_seed_companion_chain_le {q p k : ℕ} (h : PrimeChain q p k) : q≤p := by
  induction h with
  | empty => exact le_rfl
  | @descend q r p j hqr h ih =>
    exact ((Nat.le_of_mem_primeFactors hqr).trans (Nat.sub_le r 1)).trans ih

/-- Actual prefix weighted mass and upper suffix envelope, uniform
over every finite spread length and every genuine seed family above P^b. -/
theorem pratt_seed_companion_actual_prefix_suffix (θ b : ℝ)
    (hθ : 0<θ) (hθ1 : θ<1) (hb : 0<b) :
    ∃ C : ℝ,0<C ∧∀ᶠ P : ℕ in atTop,
      (∀ (A : Finset ℕ) (k : ℕ), (∀ q∈A,(P:ℝ)^b≤(q:ℝ)) →
        (∑ p∈prattSpreadAllPrimes P,((prattFixedSpreadWords A θ k p).card:ℝ)/(p:ℝ))≤
          C^k*(∑ q∈A,1/(q:ℝ))) ∧
      (∀ k : ℕ, ∀ q∈prattSpreadAllPrimes P,(P:ℝ)^b≤(q:ℝ) →
        ((prattFixedSpreadLift P θ)^[k] (prattSeedCompanionTopLift P θ)) q≤
          C^(k+1)*((P:ℝ)/Real.log (P:ℝ))/(q:ℝ)) := by
  obtain ⟨C,hC,hRows⟩ := pratt_seed_companion_true_successor_rows θ b hθ hθ1 hb
  refine ⟨C,hC,?_⟩
  filter_upwards [hRows,eventually_ge_atTop (2:ℕ)] with P hP hP2
  have hp0 : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have hV : 0<Real.log (P:ℝ) := Real.log_pos (by exact_mod_cast (show 1<P by omega))
  constructor
  · intro A k hA
    apply pratt_fixed_spread_prefix_bound_from_rows A θ k P C hC.le
    intro j hj q hq hW
    obtain ⟨u,hu⟩ := hW
    obtain ⟨r,hr,HC⟩ := (pratt_fixed_spread_words_length_chain A θ j q u hu).2
    exact hP.1 q hq ((hA r hr).trans (by exact_mod_cast pratt_seed_companion_chain_le HC))
  · intro k
    induction k with
    | zero =>
      intro q hq hqS
      simpa only [Function.iterate_zero_apply,Nat.zero_add,pow_one,div_div,mul_comm (Real.log (P:ℝ)) (q:ℝ),
        mul_div_assoc] using hP.2 q hq hqS
    | succ k ih =>
      intro q hq hqS
      rw [Function.iterate_succ_apply']
      unfold prattFixedSpreadLift
      let V := Real.log (P:ℝ)
      let E := C^(k+1)*((P:ℝ)/V)
      have hE : 0≤E := by dsimp [E]; positivity
      have hPoint (p : ℕ) (hp : p∈prattSpreadAllPrimes P) :
          (if q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ then
             ((prattFixedSpreadLift P θ)^[k] (prattSeedCompanionTopLift P θ)) p else 0)≤
          E*(if q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ then 1/(p:ℝ) else 0) := by
        split_ifs with h
        · have Hp : q≤p := (Nat.le_of_mem_primeFactors h.1).trans (Nat.sub_le p 1)
          simpa only [E,mul_one_div] using ih p hp (hqS.trans (by exact_mod_cast Hp))
        · simp
      apply (Finset.sum_le_sum hPoint).trans
      rw [←Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (hP.1 q hq hqS) hE).trans_eq
      dsimp [E,V]
      rw [pow_succ]
      ring

#print axioms pratt_seed_companion_actual_prefix_suffix

end
end Pratt
