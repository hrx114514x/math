import Suite.PrattResumeEarlyPrimeMean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 4000000

def prattEarlyPrimeHeavy (z r : ℝ) (N : ℕ) (P : Finset ℕ) : Finset ℕ :=
  P.filter (fun p=>Real.log (N:ℝ)^r < prattFullEarlyMass z p)

/-- Prime-model typical bound, conditional on the explicit progression
row count, negligible omitted roots, prime sample size, and the source
weighted series. It does not establish any of those sieve inputs. -/
theorem pratt_early_prime_typical_single (z σ α r C c : ℝ)
    (hz : 0≤z) (hz1 : z≤1) (hσ : 0≤σ) (hC : 0≤C) (hc : 0<c)
    (hr0 : 0<r) (hr : 1-α+σ<r)
    (P G : ℕ→Finset ℕ)
    (hP : ∀ N,∀ p∈P N,p.Prime∧p≤N) (hG : ∀ N,G N⊆P N)
    (hPSize : ∀ᶠ N : ℕ in atTop, c*(N:ℝ)/Real.log (N:ℝ)≤((P N).card:ℝ))
    (hOmit : Tendsto (fun N : ℕ=>(((P N\G N).card:ℕ):ℝ)/((P N).card:ℝ)) atTop (𝓝 0))
    (hCount : ∀ᶠ N : ℕ in atTop,∀ q∈(Finset.range (N+1)).filter Nat.Prime,
      (((G N).filter (fun p=>q∈(p-1).primeFactors)).card:ℝ)≤
        (C*(N:ℝ)/(Real.log N ^ α))/(q:ℝ))
    (hS : Summable (prattEarlySeriesTerm z σ)) :
    Tendsto (fun N : ℕ=>((prattEarlyPrimeHeavy z r N (P N)).card:ℝ)/((P N).card:ℝ)) atTop (𝓝 0) := by
  classical
  let K := ∑' q : ℕ,prattEarlySeriesTerm z σ q
  have hK0 : 0≤K := tsum_nonneg fun q=>pratt_early_series_term_nonneg z σ hz q
  have hNat : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hOne := (tendsto_rpow_neg_atTop hr0).comp hLog
  have hTail := (tendsto_rpow_neg_atTop (show 0<r-(1-α+σ) by linarith)).comp hLog
  let g (N : ℕ) := (((P N\G N).card:ℕ):ℝ)/((P N).card:ℝ)+
    Real.log (N:ℝ)^(-r)+(C/c*K)*Real.log (N:ℝ)^(1-α+σ-r)
  have hG0 : Tendsto g atTop (𝓝 0) := by
    have H := (hOmit.add hOne).add ((tendsto_const_nhds (x:=C/c*K)).mul hTail)
    simpa only [Function.comp_apply,neg_sub,add_zero,mul_zero] using H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG0
  · exact Eventually.of_forall fun N=>by positivity
  · filter_upwards [eventually_ge_atTop (2:ℕ),hPSize,hCount] with N hN hSize hCnt
    let L := Real.log (N:ℝ)
    let a := L^r
    have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hA : 0<a := Real.rpow_pos_of_pos hL _
    have hP0 : (0:ℝ)<(P N).card := (div_pos (mul_pos hc hN0) hL).trans_le hSize
    have hPne : (P N).Nonempty := Finset.card_pos.mp (by exact_mod_cast hP0)
    let B := (G N).filter (fun p=>a<prattFullEarlyMass z p)
    have hSub : prattEarlyPrimeHeavy z r N (P N)⊆(P N\G N)∪B := by
      intro p hp
      obtain ⟨hIn,hBig⟩ := Finset.mem_filter.mp hp
      by_cases h : p∈G N
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hBig⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hIn,h⟩)
    have hB : (B.card:ℝ)*a≤∑ p∈G N,prattFullEarlyMass z p := by
      calc
        _ = ∑ _p∈B,a := by simp
        _ ≤ ∑ p∈B,prattFullEarlyMass z p :=
          Finset.sum_le_sum fun p hp=>(Finset.mem_filter.mp hp).2.le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _=>pratt_early_mass_nonneg z hz p p)
    have h0 := pratt_early_prime_good_mean z σ α C hz hz1 hσ hC N hN (P N) (G N)
      (hG N) (hP N) hPne hCnt hS
    have hRatio : (C*(N:ℝ)/(L^α))/((P N).card:ℝ)≤(C/c)*L^(1-α) := by
      have hSize' : c*(N:ℝ)/L≤((P N).card:ℝ) := hSize
      have hSize0 : 0<c*(N:ℝ)/L := div_pos (mul_pos hc hN0) hL
      calc
        _ ≤ (C*(N:ℝ)/(L^α))/(c*(N:ℝ)/L) :=
          div_le_div_of_nonneg_left (div_nonneg (mul_nonneg hC hN0.le)
            (Real.rpow_nonneg hL.le _)) hSize0 hSize'
        _ = _ := by
          rw [Real.rpow_sub hL,Real.rpow_one]
          field_simp [hc.ne',hN0.ne',hL.ne',(Real.rpow_pos_of_pos hL α).ne'] <;> ring
    have hWeight : 0≤L^σ*K := mul_nonneg (Real.rpow_nonneg hL.le _) hK0
    have hB' : (B.card:ℝ)/(P N).card ≤ (1+(C/c*K)*L^(1-α+σ))/a := by
      apply (le_div_iff₀ hA).mpr
      calc
        _ = ((B.card:ℝ)*a)/(P N).card := by ring
        _ ≤ (∑ p∈G N,prattFullEarlyMass z p)/(P N).card := div_le_div_of_nonneg_right hB hP0.le
        _ ≤ 1+((C*(N:ℝ)/(L^α))/((P N).card:ℝ))*(L^σ*K) := h0
        _ ≤ 1+((C/c)*L^(1-α))*(L^σ*K) := add_le_add_left (mul_le_mul_of_nonneg_right hRatio hWeight) _
        _ = _ := by rw [Real.rpow_add hL]; ring
    have hBC : ((prattEarlyPrimeHeavy z r N (P N)).card:ℝ)≤((P N\G N).card:ℝ)+(B.card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    calc
      _ ≤ (((P N\G N).card:ℕ):ℝ)/(P N).card + (B.card:ℝ)/(P N).card := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hBC hP0.le
      _ ≤ (((P N\G N).card:ℕ):ℝ)/(P N).card + (1+(C/c*K)*L^(1-α+σ))/a := add_le_add_left hB' _
      _ = g N := by
        unfold g a
        change _ = _+L^(-r)+(C/c*K)*L^(1-α+σ-r)
        rw [add_div,Real.rpow_neg hL.le,Real.rpow_sub hL]
        ring

#print axioms pratt_early_prime_typical_single
end
end Pratt
