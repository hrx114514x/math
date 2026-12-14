import Suite.PPTV24QuantActualGrowthCaps
import Suite.PPTV24QuantForwardPackedData
import Suite.PPTV24QuantSmallParameterWitness

namespace LeanSuite.PPTSlot
open LeanSuite.GlueV10 (form marginalL)
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section

structure QuantGrowingTerminalFamily (m : ℕ) where
  A : Type
  B : Type
  P : Type
  [fA : Fintype A]
  [fB : Fintype B]
  [fP : Fintype P]
  [dA : DecidableEq A]
  [dB : DecidableEq B]
  [nB : Nonempty B]
  R : ℝ→Matrix (A×B) (A×B) ℂ
  x : A→ℂ
  u : P→Fin (quantGrowthTestSize m)→A→ℂ
  Proj : P→Fin (quantGrowthTestSize m)→Matrix B B ℂ
  mult : QuantitativeMultiplicity 1 (quantGrowthTestSize m) Proj
  ph : ∀ p j,(Proj p j).IsHermitian
  pi : ∀ p j,Proj p j*Proj p j=Proj p j
  a : ℕ
  exponent_pos : 0<a
  t₀ : ℝ
  C : ℝ
  cutoff_pos : 0<t₀
  coeff_nonneg : 0≤C
  real_chain : ∀ t : ℝ,0<t→t≤t₀→
    BoundedRealPPTChain (quantGrowthDimBudget m m) (m+1) A B (R t)
  exact_tests : ∀ t : ℝ,0<t→t≤t₀→
    (R t).PosSemidef ∧ (∀ p j b,(R t)*ᵥprodVec (u p j) (Proj p j*ᵥb)=0) ∧
      (form (marginalL (R t)) x x).re=1 ∧
      (∀ p,(form (marginalL (R t)) (x-∑ j,u p j) (x-∑ j,u p j)).re≤C*t^a)

attribute [instance] QuantGrowingTerminalFamily.fA QuantGrowingTerminalFamily.fB
  QuantGrowingTerminalFamily.fP QuantGrowingTerminalFamily.dA QuantGrowingTerminalFamily.dB
  QuantGrowingTerminalFamily.nB

theorem quant_growth_forward_form_terminal_family (m : ℕ) (G : QuantGrowingTerminalFamily m) :
    Nonempty (QuantGrowingForwardData m) := by
  have active (b : G.B→ℂ) (bn : b≠0) : ∃ p,∀ j,G.Proj p j*ᵥb≠0 := by
    obtain ⟨p,hp⟩:=G.mult (Fin 1) (by simp) (fun _=>b) (fun _=>bn)
    exact ⟨p,hp 0⟩
  obtain ⟨t,t0,tT,ns⟩:=quant_source_small_parameter_entangled G.R G.u G.Proj G.x
    G.ph G.pi active G.a G.exponent_pos G.t₀ G.C G.cutoff_pos G.coeff_nonneg G.exact_tests
  have bchain := quant_bounded_chain_mono (G.real_chain t t0 tT) (quant_growth_dim_budget_terminal m)
  exact quant_growing_forward_data_from_bounded_real_chain bchain ns

/-- Once the literal normalized iteration supplies its terminal
families, no geometric approximation or dimension issue remains:
the actual rational growing channel follows in every large d. -/
theorem quant_loglog_channel_from_actual_terminal_data
    (data : ∀ m : ℕ,0<m→Nonempty (QuantGrowingTerminalFamily m)) :
    ∀ᶠ d : ℕ in atTop, ∃ m : ℕ, Real.log (Real.log (d:ℝ))/36≤(m:ℝ) ∧
      ∃ K : Type, ∃ f : Fintype K, ∃ e : DecidableEq K,
        @Fintype.card K f=d ∧ @QuantRationalChannelIndex K f e m := by
  apply quant_loglog_channel_from_actual_growing_forward
  intro m hm
  obtain ⟨G⟩:=data m hm
  exact quant_growth_forward_form_terminal_family m G

#print axioms quant_growth_forward_form_terminal_family
#print axioms quant_loglog_channel_from_actual_terminal_data
end
end LeanSuite.PPTSlot
