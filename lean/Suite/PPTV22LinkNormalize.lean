import Suite.PPTV22LinkMarginals
import Suite.PPTV22TraceDominates
import Suite.PPTV15RationalChain

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL marginalR)
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "J" => Matrix (A×B) (A×B) ℂ

theorem trace_entryRat (X : J) (h : EntryRat X) : CoeffRat X.trace :=
  coeffRat_finset_sum Finset.univ _ (fun a _ => h a a)

theorem actual_normalized_link (X : J) (hX : RationalPPTLink X) (hn : X≠0)
    (g : ℚ) (hg : 0<g) :
    ∃ c : ℝ, 0<c ∧
      let Y := (c:ℂ)•X
      RationalPPTLink Y ∧ Y.trace=(g:ℂ) ∧
      (((g:ℂ)•1)-marginalL Y).PosSemidef ∧
      (((g:ℂ)•1)-marginalR Y).PosSemidef := by
  obtain ⟨q,hq⟩ := trace_entryRat X hX.2.2.2
  have qR : (q:ℝ)=X.trace.re := by
    have t := congrArg Complex.re hq
    simpa using t
  have hq0 : 0<(q:ℝ) := qR.symm ▸ psd_trace_pos_of_nonzero X hX.1 hn
  let c := (g:ℝ)/(q:ℝ)
  have cpos : 0<c := div_pos (by exact_mod_cast hg) hq0
  have cQ : ((g/q:ℚ):ℂ)=(c:ℂ) := by
    dsimp [c]
    push_cast
    rfl
  refine ⟨c,cpos,?_⟩
  dsimp only
  have p := LeanSuite.GlueV10.real_smul_psd c cpos.le hX.1
  have t : (((c:ℂ)•X):J).trace=(g:ℂ) := by
    rw [Matrix.trace_smul,smul_eq_mul,← cQ,← hq]
    push_cast
    have qNZ : (q:ℂ)≠0 := by
      exact_mod_cast (show q≠0 by exact_mod_cast hq0.ne')
    field_simp
  refine ⟨⟨p,?_,?_,entryRat_smul hX.2.2.2 ⟨g/q,cQ⟩⟩,t,?_,?_⟩
  · rw [ptWord_smul,hX.2.1]
  · change (c:ℂ)•ptLabel X=(c:ℂ)•X
    rw [hX.2.2.1]
  · have h := psd_trace_ceiling _ (LeanSuite.GlueV10.marginalL_psd p)
    rwa [link_input_marginal_trace,t] at h
  · have h := psd_trace_ceiling _ (LeanSuite.GlueV10.marginalR_psd p)
    rwa [link_output_marginal_trace,t] at h

#print axioms actual_normalized_link
end
end LeanSuite.PPTSlot
