import Suite.PPTV15EntryRational

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

section gr
variable {Q L F D : Type} [Fintype Q] [Fintype L] [Fintype F]
variable [DecidableEq Q] [DecidableEq L]

theorem realGroupedC0_entryRat (b : Q→L→L→F→D→ℂ)
    (hb : ∀ q a a' j d, CoeffRat (b q a a' j d)) : EntryRat (realGroupedC0 b) := by
  unfold realGroupedC0 gramFamily
  apply entryRat_sum
  rintro ⟨q,a,a',k⟩ _
  have he (p : (Q×L)×D) : CoeffRat (overlapDifference (q,a) (q,a') (b q a a' k) p) := by
    unfold overlapDifference
    apply coeffRat_sub <;> split_ifs <;> first | exact hb q a a' k p.2 | exact coeffRat_zero
  intro i j
  exact coeffRat_mul (he i) (coeffRat_star (he j))

theorem labelProjector_entryRat (P : Q×L→Matrix D D ℂ) (h : ∀ a, EntryRat (P a)) :
    EntryRat (labelProjector P) := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  simp only [labelProjector,Matrix.of_apply]
  split_ifs <;> first | exact h a i j | exact coeffRat_zero

theorem cplxRat_entryRat (P : Matrix D D ℚ) : EntryRat (cplxRat P) := fun i j => ⟨P i j,rfl⟩
end gr

variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]

theorem tensorProductVec_rat (v : R→A→ℂ) (h : ∀ r i, CoeffRat (v r i)) (d : R→A) :
    CoeffRat (tensorProductVec v d) :=
  coeffRat_finset_prod Finset.univ _ (fun r _ => h r (d r))

theorem wordReplace_rat (α u : A→ℂ) (r : R)
    (ha : ∀ i, CoeffRat (α i)) (hu : ∀ i, CoeffRat (u i)) (d : R→A) :
    CoeffRat (wordReplace α r u d) := by
  unfold wordReplace
  apply tensorProductVec_rat
  intro s i
  by_cases e : s=r
  · subst s; simpa using hu i
  · simpa [Function.update_of_ne e] using ha i

theorem wordDouble_rat (α u v : A→ℂ) (r s : R)
    (ha : ∀ i, CoeffRat (α i)) (hu : ∀ i, CoeffRat (u i)) (hv : ∀ i, CoeffRat (v i)) (d : R→A) :
    CoeffRat (wordDouble α r s u v d) := by
  unfold wordDouble
  apply tensorProductVec_rat
  intro t i
  by_cases e : t=s
  · subst t; simpa using hv i
  · rw [Function.update_of_ne e]
    by_cases f : t=r
    · subst t; simpa using hu i
    · simpa [Function.update_of_ne f] using ha i

theorem actualSymBlock_entryRat {L D : Type} [DecidableEq L] (a b : L) (u v : D→ℂ)
    (hu : ∀ i, CoeffRat (u i)) (hv : ∀ i, CoeffRat (v i)) :
    EntryRat (actualSymBlock a b u v) := by
  have ep (a : L) (v : D→ℂ) (hv : ∀ i, CoeffRat (v i)) (p : L×D) :
      CoeffRat (placeLabel a v p) := by
    unfold placeLabel
    split_ifs <;> first | exact hv p.2 | exact coeffRat_zero
  unfold actualSymBlock
  apply entryRat_smul _ (show CoeffRat (1/2:ℂ) from ⟨1/2,by norm_num⟩)
  apply entryRat_add <;> intro i j
  · exact coeffRat_mul (ep a u hu i) (coeffRat_star (ep b v hv j))
  · exact coeffRat_mul (ep a v hv i) (coeffRat_star (ep b u hu j))

theorem assembleC1_entryRat (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (ha : ∀ i, CoeffRat (α i)) (hu : ∀ q r j i, CoeffRat (u q r j i)) :
    EntryRat (assembleC1 α S u pick) := by
  classical
  unfold assembleC1
  apply entryRat_sum
  intro q _
  apply entryRat_sum
  intro q' _
  by_cases h : q=q'
  · subst q'
    rw [dif_pos rfl]
    unfold actualC1Diag
    apply entryRat_sum
    intro r _
    apply entryRat_sum
    intro s _
    apply entryRat_smul _ (show CoeffRat (1/12:ℂ) from ⟨1/12,by norm_num⟩)
    apply entryRat_sum
    intro i _
    apply entryRat_sum
    intro j _
    exact actualSymBlock_entryRat _ _ _ _
      (wordReplace_rat _ _ _ ha (hu q r i)) (wordReplace_rat _ _ _ ha (hu q s j))
  · rw [dif_neg h]
    let z := pick q q' h
    change EntryRat (actualC1Cross _ _ q q' z.r z.s z.r' z.s')
    unfold actualC1Cross
    apply entryRat_sum
    intro i _
    apply entryRat_sum
    intro i' _
    apply entryRat_sum
    intro j _
    apply entryRat_sum
    intro j' _
    exact actualSymBlock_entryRat _ _ _ _
      (wordDouble_rat _ _ _ _ _ ha (hu q z.r i) (hu q' z.r' i'))
      (wordDouble_rat _ _ _ _ _ ha (hu q z.s j) (hu q' z.s' j'))

#print axioms assembleC1_entryRat
end
end LeanSuite.PPTSlot
