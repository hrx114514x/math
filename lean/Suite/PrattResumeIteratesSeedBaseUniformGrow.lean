import Suite.PrattResumeIteratesSeedBaseGrowth
import Suite.PrattResumePrimeDyadElementaryLower
import Suite.PrattResumeIteratesDyadicBV

namespace Pratt
open Filter Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- One uniform bounded-depth induction step. A reciprocal mass
c*exp(-δ*T) in the actual [M^(1/10), M^(1/5)] child band suffices;
BV remainder is absorbed uniformly whenever log M≥α*exp(η*T). -/
theorem pratt_seed_base_growth_uniform_from_mass
    (η δ α c : ℝ) (hη : 0<η) (hδ : 0≤δ) (hα : 0<α) (hc : 0<c)
    (hBV : PrattIteratesDyadicBV) :
    ∃ c' : ℝ,0<c' ∧ ∀ᶠ M : ℕ in atTop,
      ∀ (X j : ℕ) (e : PrattIteratesSeedChoice) (T : ℝ) (A : Finset ℕ),
      2≤j → α*Real.exp (η*T)≤Real.log (M:ℝ) →
      (∀ q∈A,q.Prime ∧ M≤q^10 ∧ (q:ℝ)≤(M:ℝ)^(1/5:ℝ) ∧ PrattIteratesSeedAt X e (j-1) q) →
      c*Real.exp (-δ*T)≤(∑ q∈A,1/(q:ℝ)) →
      c'*Real.exp (-δ*T)*(M:ℝ)/Real.log (M:ℝ) ≤
        (((prattSeedPrimeDyad M).filter (fun p=>PrattIteratesSeedAt X e j p)).card:ℝ) := by
  let D := δ/η
  let L := Real.log 4/6
  have hD : 0≤D := by dsimp [D]; positivity
  have hL : 0<L := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let c' := L*c/44
  have hc' : 0<c' := by dsimp [c']; positivity
  obtain ⟨K,hK,hBudget⟩ := hBV (D+2) (by linarith)
  let H := L*c*(α^D)/4
  have hH : 0<H := by dsimp [H]; positivity
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hK' := (hLog.const_mul_atTop hH).eventually_ge_atTop K
  refine ⟨c',hc',?_⟩
  filter_upwards [hBudget,hK',pratt_prime_dyad_count_elementary,eventually_ge_atTop (33:ℕ)]
    with M hB hK'' hPr hM
  intro X j e T A hj hScale hA hMass
  let V := Real.log (M:ℝ)
  let B := ⌊(M:ℝ)^(1/4:ℝ)⌋₊
  have hM1 : (1:ℝ)<M := by exact_mod_cast (show 1<M by omega)
  have hM0 := zero_lt_one.trans hM1
  have hV : 0<V := Real.log_pos hM1
  have hA' (q : ℕ) (hq : q∈A) : q.Prime ∧ M≤q^10 ∧ q≤B ∧ PrattIteratesSeedAt X e (j-1) q := by
    obtain ⟨hp,hlo,hup,hg⟩ := hA q hq
    refine ⟨hp,hlo,?_,hg⟩
    apply (Nat.le_floor_iff (by positivity)).mpr
    exact hup.trans (Real.rpow_le_rpow_of_exponent_le hM1.le (by norm_num))
  have hBVbound := hB
  change prattSeedBVBudget M B ≤ K*(M:ℝ)/V^(D+2) at hBVbound
  have hPow := Real.rpow_le_rpow (mul_pos hα (Real.exp_pos _)).le hScale hD
  rw [Real.mul_rpow hα.le (Real.exp_nonneg _),←Real.exp_mul] at hPow
  have he : η*T*D=δ*T := by dsimp [D]; field_simp [hη.ne']; ring
  rw [he] at hPow
  have hScale' : α^D/V^D≤Real.exp (-δ*T) := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hV D)).mpr
      (show α^D≤Real.exp (-δ*T)*V^D from
        calc
          α^D = Real.exp (-δ*T)*(α^D*Real.exp (δ*T)) := by
            rw [←mul_assoc (Real.exp (-δ*T)) (α^D) (Real.exp (δ*T)),
              mul_comm (Real.exp (-δ*T)) (α^D),mul_assoc,←Real.exp_add]
            simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hPow (Real.exp_nonneg _))
    exact h
  have hAbsorb : prattSeedBVBudget M B≤(L*c/4)*Real.exp (-δ*T)*(M:ℝ)/V := by
    apply hBVbound.trans
    change K≤H*V at hK''
    have hVpow : 0<V^(D+2) := Real.rpow_pos_of_pos hV _
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK'' hM0.le) hVpow.le).trans
    have hId : H*V*(M:ℝ)/V^(D+2)=(L*c/4)*(α^D/V^D)*(M:ℝ)/V := by
      rw [Real.rpow_add hV,show V^(2:ℝ)=V^(2:ℕ) by norm_cast] 
      dsimp only [H]
      field_simp [hV.ne',(Real.rpow_pos_of_pos hV D).ne'] <;> ring
    rw [hId]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hScale' (by positivity)) hM0.le) hV.le
  have hPrime : L*(M:ℝ)/Real.log (2*(M:ℝ))≤(prattSeedPrimeDyad M).card := hPr
  have hLog2 := Real.log_le_log (show (0:ℝ)<2 by norm_num)
    (by exact_mod_cast (show 2≤M by omega) : (2:ℝ)≤M)
  have hLogE : Real.log (2*(M:ℝ))=Real.log 2+V := by
    dsimp only [V]
    rw [Real.log_mul (by norm_num) hM0.ne']
  have hW : (L/2)*(M:ℝ)/V≤(prattSeedPrimeDyad M).card := by
    have hTmp : L*(M:ℝ)/(2*V)≤L*(M:ℝ)/Real.log (2*(M:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by rw [hLogE]; positivity)
        (by rw [hLogE]; linarith)
    exact (le_of_eq (by ring : (L/2)*(M:ℝ)/V=L*(M:ℝ)/(2*V))).trans (hTmp.trans hPrime)
  have hGrow := pratt_seed_bounded_depth_growth_from_BV X M B j e A hM hj hA'
  have hMain := mul_le_mul hW hMass (by positivity) (by positivity)
  have hWhole := (sub_le_sub hMain hAbsorb).trans hGrow
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<11 by norm_num)
  exact (le_of_eq (by dsimp only [c',V]; ring)).trans hWhole

#print axioms pratt_seed_base_growth_uniform_from_mass
end
end Pratt
