import Suite.PrattResumeIteratesSeedExactCut
import Suite.PrattResumeIteratesSeedSpreadMesh
import Suite.PrattResumeIteratesSeedTrimKernel
import Suite.PrattResumeIteratesSeedFixedErrorBudgetMonotone
import Suite.PrattResumeIteratesSeedConeStep

namespace Pratt
open Set MeasureTheory Classical
open scoped Topology BigOperators Interval
noncomputable section
set_option maxHeartbeats 6500000

/-- The analytic fixed-length first and second moment inputs are
kept independently and state actual restricted descending paths
and ordered collision data. This theorem does the complete final
local capped induction assembly, not either analytic estimate. -/
theorem pratt_seed_local_induction_from_fixed_moments_monotone
    (K : ℕ) (θ γ b a η δ H C₁ C₂ : ℝ)
    (hγ : 0≤γ) (hγ1 : γ≤1) (hη : 0<η) (hδ : 0≤δ)
    (hH : 0<H) (hC₁ : 0≤C₁) (hC₂ : 0≤C₂) :
  ∃ ξ c₀ : ℝ, 0<ξ ∧ ξ<1/2 ∧ 0<c₀ ∧
  ∀ c : ℝ, 0<c → c≤c₀ → ∃ V₀ : ℝ, 1≤V₀ ∧ ∀ (X j N : ℕ) (A : Finset ℕ) (e : PrattIteratesSeedChoice) (Lη Lδ : ℝ),
    2≤N → K<j → 0<Lη → 0≤Lδ →
    let V := Real.log (N:ℝ)
    let Dcap := prattSeedConeCap Lδ γ Lη (N:ℝ)
    let w := fun q : ℕ => prattSeedSpreadG K θ (Real.log (q:ℝ)/V)
    V₀≤V → V^(-δ/η)≤Dcap →
    (∀ q∈A, 0<q ∧ H≤w q ∧ w q/(q:ℝ)≤c*Dcap ∧ PrattIteratesSeedAt X e (j-K) q) →
    4*c*Dcap≤∑ q∈A,w q/(q:ℝ) →
    (∀ S⊆A,
       let s := ∑ q∈S,1/(q:ℝ)
       let J := ∑ q∈S,w q/(q:ℝ)
       ((N:ℝ)/V)*(J-C₁*(s*V^(-(1/20:ℝ))+V^(1-(δ/η+2)))) ≤
       ∑ p∈prattSeedPrimeDyad N,((prattFixedOriginalWords N S θ K p).card:ℝ)) →
    (∀ S⊆A,
       let s := ∑ q∈S,1/(q:ℝ)
       (∑ p∈prattSeedPrimeDyad N,(((prattFixedOriginalWords N S θ K p).offDiag.card):ℝ))/2 ≤
       ((N:ℝ)/V)*C₂*((ξ+1/V)*s+s^2/ξ)) →
    c*prattSeedConeCap Lδ γ Lη (2*(N:ℝ))*(2*(N:ℝ))/Real.log (2*(N:ℝ)) ≤
      (((prattSeedPrimeDyad N).filter (fun p=>PrattIteratesSeedAt X e j p)).card:ℝ) := by
  obtain ⟨ξ,c₀,hξ,hξ1,hc₀,hBudget⟩ :=
    pratt_seed_fixed_spread_error_budget_monotone η δ (5/H) C₁ C₂ hη hδ (by positivity) hC₁ hC₂
  refine ⟨ξ,c₀,hξ,hξ1,hc₀,?_⟩
  intro c hc hcc
  obtain ⟨V₀,hV₀,hBudget⟩ := hBudget c hc hcc
  refine ⟨V₀,hV₀,?_⟩
  intro X j N A e Lη Lδ hN hK hLη hLδ
  dsimp only
  intro hLV hDC hA hMass hFirst hPairs
  let V := Real.log (N:ℝ)
  let Dcap := prattSeedConeCap Lδ γ Lη (N:ℝ)
  let w := fun q : ℕ => prattSeedSpreadG K θ (Real.log (q:ℝ)/V)
  have hV : 0<V := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hD0 : 0≤Dcap := (Real.rpow_pos_of_pos hV _).le.trans hDC
  have hD1 : Dcap≤1 := min_le_left _ _
  obtain ⟨S,hS,hJlow,hJup,hSsmall⟩ := pratt_seed_trim_kernel A w c Dcap H hc.le hD0 hH
    (fun q hq=>⟨(hA q hq).1,(hA q hq).2.1,(hA q hq).2.2.1⟩) hMass
  let s := ∑ q∈S,1/(q:ℝ)
  let J := ∑ q∈S,w q/(q:ℝ)
  have hs0 : 0≤s := Finset.sum_nonneg (fun q _=>by positivity)
  have hs : s≤(5/H)*c*Dcap := hSsmall.trans_eq (by ring)
  have hNet := hBudget V Dcap s J hLV hDC hD1 hs0 hs hJlow
  have hC := pratt_fixed_original_stripe_induction_count X j K N S θ e hK
    (fun q hq=>(hA q (hS hq)).2.2.2)
  have hFull := (sub_le_sub (hFirst S hS) (hPairs S hS)).trans hC
  have hScaled := mul_le_mul_of_nonneg_left hNet (show 0≤(N:ℝ)/V by positivity)
  have hTgt : ((N:ℝ)/V)*(5/2*c*Dcap)≤
      (((prattSeedPrimeDyad N).filter (fun p=>PrattIteratesSeedAt X e j p)).card:ℝ) := by
    apply hScaled.trans
    convert hFull using 1
    dsimp only [V,s,J,w]
    ring
  apply le_trans _ hTgt
  have hDouble := pratt_seed_spread_cap_double_budget Lη Lδ γ (N:ℝ) hLη hLδ hγ hγ1
    (by exact_mod_cast (show 1<N by omega))
  have hMul := mul_le_mul_of_nonneg_left hDouble hc.le
  have hNE : 0<(N:ℝ)/V := by positivity
  have H := mul_nonneg (show 0≤(N:ℝ)/V by positivity) (show 0≤c*Dcap by positivity)
  change c*prattSeedConeCap Lδ γ Lη (2*(N:ℝ))*(2*(N:ℝ))/Real.log (2*(N:ℝ))≤_
  change c*(prattSeedConeCap Lδ γ Lη (2*(N:ℝ))*(2*(N:ℝ))/Real.log (2*(N:ℝ)))≤
      c*(2*(Dcap*(N:ℝ)/V)) at hMul
  calc
    _ = c*(prattSeedConeCap Lδ γ Lη (2*(N:ℝ))*(2*(N:ℝ))/Real.log (2*(N:ℝ))) := by ring
    _ ≤ c*(2*(Dcap*(N:ℝ)/V)) := hMul
    _ = 2*(((N:ℝ)/V)*(c*Dcap)) := by ring
    _ ≤ (5/2)*(((N:ℝ)/V)*(c*Dcap)) := mul_le_mul_of_nonneg_right (by norm_num) H
    _ = _ := by ring

#print axioms pratt_seed_local_induction_from_fixed_moments_monotone
end
end Pratt
