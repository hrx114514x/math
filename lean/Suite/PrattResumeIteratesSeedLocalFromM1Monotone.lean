import Suite.PrattResumeIteratesSeedLocalAssemblyMonotone
import Suite.PrattResumeIteratesSeedCompanionM2

namespace Pratt
open Filter Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Exact source local induction with actual M2 discharged. The only
analytic moment premise remaining here is the stated first moment. -/
theorem pratt_seed_local_induction_from_first_moment_monotone
    (K : ℕ) (θ b γ η δ H C₁ : ℝ)
    (hθ : 0<θ) (hθ1 : θ<1) (hb : 0<b)
    (hγ : 0≤γ) (hγ1 : γ≤1) (hη : 0<η) (hδ : 0≤δ)
    (hH : 0<H) (hC₁ : 0≤C₁) :
  ∃ c₀ : ℝ,0<c₀ ∧ ∀ c : ℝ,0<c → c≤c₀ → ∃ V₀ : ℝ,1≤V₀ ∧ ∀ᶠ N : ℕ in atTop,
  ∀ (X j : ℕ) (A : Finset ℕ) (e : PrattIteratesSeedChoice) (Lη Lδ : ℝ),
    K<j → 0<Lη → 0≤Lδ →
    let V := Real.log (N:ℝ)
    let Dcap := prattSeedConeCap Lδ γ Lη (N:ℝ)
    let w := fun q : ℕ => prattSeedSpreadG K θ (Real.log (q:ℝ)/V)
    V₀≤V → V^(-δ/η)≤Dcap →
    (∀ q∈A,(N:ℝ)^b≤(q:ℝ)) →
    (∀ q∈A, 0<q ∧ H≤w q ∧ w q/(q:ℝ)≤c*Dcap ∧ PrattIteratesSeedAt X e (j-K) q) →
    4*c*Dcap≤∑ q∈A,w q/(q:ℝ) →
    (∀ S⊆A,
       let s := ∑ q∈S,1/(q:ℝ)
       let J := ∑ q∈S,w q/(q:ℝ)
       ((N:ℝ)/V)*(J-C₁*(s*V^(-(1/20:ℝ))+V^(1-(δ/η+2)))) ≤
         ∑ p∈prattSeedPrimeDyad N,((prattFixedOriginalWords N S θ K p).card:ℝ)) →
    c*prattSeedConeCap Lδ γ Lη (2*(N:ℝ))*(2*(N:ℝ))/Real.log (2*(N:ℝ)) ≤
      (((prattSeedPrimeDyad N).filter (fun p=>PrattIteratesSeedAt X e j p)).card:ℝ) := by
  obtain ⟨C₂,hC₂,hM2⟩ := pratt_seed_companion_M2 K θ b hθ hθ1 hb
  obtain ⟨ξ,c₀,hξ,hξu,hc₀,hAs⟩ :=
    pratt_seed_local_induction_from_fixed_moments_monotone K θ γ b θ η δ H C₁ C₂
      hγ hγ1 hη hδ hH hC₁ hC₂.le
  refine ⟨c₀,hc₀,?_⟩
  intro c hc hcc
  obtain ⟨V₀,hV₀,hAs⟩ := hAs c hc hcc
  refine ⟨V₀,hV₀,?_⟩
  filter_upwards [hM2 ξ hξ,eventually_ge_atTop (2:ℕ)] with N hM hN
  intro X j A e Lη Lδ hj hLη hLδ
  dsimp only
  intro hv hDC hBase hGood hMass hM1
  apply hAs X j N A e Lη Lδ hN hj hLη hLδ hv hDC hGood hMass hM1
  intro S hS
  dsimp only
  have H₂ := hM S (fun q hq=>hBase q (hS hq))
  dsimp only at H₂
  have hNon : 0≤∑ p∈prattSeedPrimeDyad N,(((prattFixedOriginalWords N S θ K p).offDiag.card):ℝ) :=
    Finset.sum_nonneg (fun _ _=>by positivity)
  exact (div_le_self hNon (by norm_num)).trans (H₂.trans_eq (by ring))

#print axioms pratt_seed_local_induction_from_first_moment_monotone
end
end Pratt
