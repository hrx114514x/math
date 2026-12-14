import Suite.PrattResumeIteratesSeedLocalFromM1Monotone
import Suite.PrattResumeIteratesSeedCompanionM1

namespace Pratt
open Filter Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Exact local fixed-depth seed induction in iterates §2, with both
moment premises discharged. Only literal manuscript P remains. -/
theorem pratt_seed_local_induction_from_P_monotone
    (hP : PrattProgressionP) (K : ℕ) (θ b γ η δ H : ℝ)
    (hK : 0<K) (hθ : 0<θ) (hθ1 : θ<1) (hb : 0<b)
    (hγ : 0≤γ) (hγ1 : γ≤1) (hη : 0<η) (hδ : 0≤δ) (hH : 0<H) :
  ∃ c₀ : ℝ,0<c₀ ∧ ∀ c : ℝ,0<c → c≤c₀ → ∃ V₀ : ℝ,1≤V₀ ∧ ∀ᶠ N : ℕ in atTop,
  ∀ (X j : ℕ) (A : Finset ℕ) (e : PrattIteratesSeedChoice) (Lη Lδ : ℝ),
    K<j → 0<Lη → 0≤Lδ →
    let V := Real.log (N:ℝ)
    let Dcap := prattSeedConeCap Lδ γ Lη (N:ℝ)
    let w := fun q : ℕ => prattSeedSpreadG K θ (Real.log (q:ℝ)/V)
    V₀≤V → V^(-δ/η)≤Dcap →
    (∀ q∈A,q.Prime ∧ (N:ℝ)^b≤(q:ℝ) ∧ (q:ℝ)≤(N:ℝ)^(θ^K)) →
    (∀ q∈A, H≤w q ∧ w q/(q:ℝ)≤c*Dcap ∧ PrattIteratesSeedAt X e (j-K) q) →
    4*c*Dcap≤∑ q∈A,w q/(q:ℝ) →
    c*prattSeedConeCap Lδ γ Lη (2*(N:ℝ))*(2*(N:ℝ))/Real.log (2*(N:ℝ)) ≤
      (((prattSeedPrimeDyad N).filter (fun p=>PrattIteratesSeedAt X e j p)).card:ℝ) := by
  obtain ⟨C₁,hC₁,hM1⟩ := pratt_seed_companion_M1 hP K θ b (δ/η+2) hK hθ hθ1 hb (by positivity)
  obtain ⟨c₀,hc₀,hAs⟩ := pratt_seed_local_induction_from_first_moment_monotone K θ b γ η δ H C₁
    hθ hθ1 hb hγ hγ1 hη hδ hH hC₁
  refine ⟨c₀,hc₀,?_⟩
  intro c hc hcc
  obtain ⟨V₀,hV₀,hAs⟩ := hAs c hc hcc
  refine ⟨V₀,hV₀,?_⟩
  filter_upwards [hM1,hAs] with N hMN hAS
  intro X j A e Lη Lδ hj hLη hLδ
  dsimp only
  intro hv hDC hBase hGood hMass
  apply hAS X j A e Lη Lδ hj hLη hLδ hv hDC (fun q hq=>(hBase q hq).2.1)
    (fun q hq=>⟨(hBase q hq).1.pos,hGood q hq⟩) hMass
  intro S hS
  dsimp only
  have HM := hMN S (fun q hq=>hBase q (hS hq))
  dsimp only at HM
  have Hleft := (abs_le.mp HM).1
  linear_combination Hleft

#print axioms pratt_seed_local_induction_from_P_monotone
end
end Pratt
