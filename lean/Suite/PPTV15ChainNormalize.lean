import Suite.PPTV15ChainCompression

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem rational_normalization_scalar (X : Matrix (A×B) (A×B) ℂ) (a : A→ℂ)
    (hX : EntryRat X) (ha : ∀ i,CoeffRat (a i)) :
    CoeffRat (((anchorMarginalValue X a)⁻¹:ℝ):ℂ) := by
  obtain ⟨q,hq⟩ := form_entryRat (bobMarginal X) a a (bobMarginal_entryRat X hX) ha ha
  have hqr : (q:ℝ)=anchorMarginalValue X a := by
    have h := congrArg Complex.re hq
    simpa [anchorMarginalValue] using h
  refine ⟨q⁻¹,?_⟩
  push_cast
  apply congrArg Inv.inv
  simpa only [Complex.ofReal_ratCast] using congrArg (fun x : ℝ => (x:ℂ)) hqr

theorem rational_ppt_chain_link {m : ℕ} (X : Matrix (A×B) (A×B) ℂ)
    (hX : RationalPPTChain m A B X) : RationalPPTLink X := by
  induction hX with
  | one h => exact h
  | cons h _ ih =>
    obtain ⟨ps,w,l,e⟩ := h
    obtain ⟨qt,wy,ly,ey⟩ := ih
    obtain ⟨el,ew⟩ := entryContract_both_pt_fixed _ _ l wy
    exact ⟨entryContract_psd _ _ ps qt,ew,el,entryContract_entryRat _ _ e ey⟩

theorem rational_ppt_chain_normalize {m : ℕ} (X : Matrix (A×B) (A×B) ℂ)
    (hX : RationalPPTChain m A B X) (a : A→ℂ) (ha : ∀ i,CoeffRat (a i)) :
    RationalPPTChain m A B (normalizeAtAnchor X a) := by
  obtain ⟨ps,_,_,e⟩ := rational_ppt_chain_link X hX
  have hh : (bobMarginal X).PosSemidef := by
    rw [bobMarginal_eq_marginalL]
    exact LeanSuite.GlueV10.marginalL_psd ps
  exact rational_ppt_chain_nonneg_smul _ hX _ (inv_nonneg.mpr (Complex.nonneg_iff.mp (hh.2 a)).1)
    (rational_normalization_scalar X a e ha)

#print axioms rational_ppt_chain_link
#print axioms rational_ppt_chain_normalize
end
end LeanSuite.PPTSlot
