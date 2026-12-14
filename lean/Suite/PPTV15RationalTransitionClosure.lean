import Suite.PPTV15NormalizeTransition
import Suite.PPTV15EntryRational
import Suite.PPTV15TensorMarginal

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B D L R : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype L] [Fintype R]

theorem partyTensorPower_entryRat (X : R→Matrix (A×B) (A×B) ℂ) (h : ∀ r, EntryRat (X r)) :
    EntryRat (partyTensorPower X) := by
  intro i j
  exact coeffRat_finset_prod Finset.univ _ (fun r _ => h r _ _)

theorem entryContract_entryRat (X : Matrix (L×D) (L×D) ℂ) (Y : Matrix (D×B) (D×B) ℂ)
    (hX : EntryRat X) (hY : EntryRat Y) : EntryRat (entryContract X Y) := by
  intro i j
  exact coeffRat_finset_sum Finset.univ _ (fun d _ => coeffRat_finset_sum Finset.univ _
    (fun e _ => coeffRat_mul (hX _ _) (hY _ _)))

theorem bobMarginal_entryRat (X : Matrix (A×B) (A×B) ℂ) (hX : EntryRat X) :
    EntryRat (bobMarginal X) := by
  intro i j
  exact coeffRat_finset_sum Finset.univ _ (fun b _ => hX _ _)

theorem form_entryRat (X : Matrix A A ℂ) (a b : A→ℂ) (hX : EntryRat X)
    (ha : ∀ i, CoeffRat (a i)) (hb : ∀ i, CoeffRat (b i)) :
    CoeffRat (LeanSuite.GlueV10.form X a b) := by
  exact coeffRat_finset_sum Finset.univ _ (fun i _ => coeffRat_mul (coeffRat_star (ha i))
    (coeffRat_finset_sum Finset.univ _ (fun j _ => coeffRat_mul (hX i j) (hb j))))

/-- Rationality after the actual post-composition anchor rescaling. -/
theorem normalizeAtAnchor_entryRat [DecidableEq A] [DecidableEq B]
    (X : Matrix (A×B) (A×B) ℂ) (a : A→ℂ) (hX : EntryRat X) (ha : ∀ i, CoeffRat (a i)) :
    EntryRat (normalizeAtAnchor X a) := by
  obtain ⟨q,hq⟩ := form_entryRat (bobMarginal X) a a (bobMarginal_entryRat X hX) ha ha
  have hqr : (q:ℝ)=anchorMarginalValue X a := by
    have h := congrArg Complex.re hq
    simpa [anchorMarginalValue] using h
  apply entryRat_smul hX
  refine ⟨q⁻¹,?_⟩
  push_cast
  apply congrArg Inv.inv
  simpa only [Complex.ofReal_ratCast] using congrArg (fun x : ℝ => (x:ℂ)) hqr

#print axioms normalizeAtAnchor_entryRat
#print axioms entryContract_entryRat
end
end LeanSuite.PPTSlot
