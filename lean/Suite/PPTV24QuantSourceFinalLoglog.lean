import Suite.PPTV24QuantSourceUniformInduction
import Suite.PPTV24QuantGrowthFromTerminalFamily
namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form marginalL)
noncomputable section
set_option maxHeartbeats 2000000

theorem quant_source_actual_terminal_family (m : ℕ) : Nonempty (QuantGrowingTerminalFamily m) := by
  obtain ⟨T⟩ := quant_source_growing_stages_exist m m le_rfl
  let S := T.model
  have mu : QuantitativeMultiplicity 1 (quantGrowthTestSize m) S.Proj := by
    simpa only [quant_growth_multiplicity_terminal] using S.multiplicity
  refine ⟨⟨T.A,T.B,T.P,S.R,S.anchor,S.u,S.Proj,mu,S.proj_hermitian,S.proj_idempotent,
    6^m,by positivity,S.delta,S.errorConstant,S.delta_pos,S.error_nonneg,S.chain,?_⟩⟩
  intro t ht hd
  have ch := S.chain t ht hd
  exact ⟨(quant_real_ppt_chain_link (quant_bounded_chain_forget ch)).1,S.ker t ht hd,
    by rw [S.anchor_norm t ht hd]; simp,S.defect t ht hd⟩

theorem quant_source_actual_growing_forward_data (m : ℕ) : Nonempty (QuantGrowingForwardData m) := by
  obtain ⟨S⟩ := quant_source_actual_terminal_family m
  exact quant_growth_forward_form_terminal_family m S

/-- The original growing-seed log-log bound, including rationality,
both PT fixed points, bistochasticity and the exact two successive
terminal entanglement-breaking tests in every large dimension. -/
theorem quant_source_actual_loglog_rational_bistochastic_EB :
    ∀ᶠ d : ℕ in atTop, ∃ m : ℕ, Real.log (Real.log (d:ℝ))/36≤(m:ℝ) ∧
      ∃ K : Type, ∃ f : Fintype K, ∃ e : DecidableEq K,
        @Fintype.card K f=d ∧ @QuantRationalChannelIndex K f e m :=
  quant_loglog_channel_from_actual_terminal_data (fun m _=>quant_source_actual_terminal_family m)

#print axioms quant_source_actual_loglog_rational_bistochastic_EB
end
end LeanSuite.PPTSlot

