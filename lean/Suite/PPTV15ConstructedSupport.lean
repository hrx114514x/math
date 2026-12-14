import Suite.PPTV15ConstructedCompletion
import Suite.PPTV15LabelProjector
import Suite.PPTV15ProjectorSupport

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "W" => D→ℂ
local notation "L" => Q × R × R × F × F
local notation "M" => Matrix (L×D) (L×D) ℂ

theorem assembleC1_supported
    (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (huU : ∀ q r i, u q r i∈U q r i)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (P : L→Matrix D D ℂ) (hP : ∀ a, (P a).IsHermitian)
    (hFix : ∀ a v, v∈fullTestSpace α S U a → P a*ᵥv=v) :
    labelProjector P * symmetricPart (assembleC1 α S u pick) * labelProjector P =
      symmetricPart (assembleC1 α S u pick) := by
  let H := labelProjector P
  have hH : H.IsHermitian := labelProjector_hermitian P hP
  have eFix (a : L) (v : W) (hv : v∈actualTestSpace α S u a) : H*ᵥplaceLabel a v=placeLabel a v := by
    unfold H
    rw [labelProjector_place,hFix a v (actualTestSpace_le_fullTestSpace α S u U huU a hv)]
  have e : H*assembleC1 α S u pick*H=assembleC1 α S u pick := by
    unfold assembleC1
    apply support_finite_sum
    intro q _
    apply support_finite_sum
    intro q' _
    by_cases h : q=q'
    · subst q'
      rw [dif_pos rfl]
      unfold actualC1Diag
      apply support_finite_sum
      intro r hr
      apply support_finite_sum
      intro s hs
      obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hs
      apply support_smul
      apply support_finite_sum
      intro i _
      apply support_finite_sum
      intro j _
      have e1 : wordReplace α r (u q r i)∈actualTestSpace α S u (q,r,s,i,j) := by
        rw [actualTestSpace,if_pos ⟨hr,hs,hne.symm⟩]
        exact Submodule.mem_sup_left (markedLine_word _ _ _)
      have e2 : wordReplace α s (u q s j)∈actualTestSpace α S u (q,r,s,i,j) := by
        rw [actualTestSpace,if_pos ⟨hr,hs,hne.symm⟩]
        exact Submodule.mem_sup_right (markedLine_word _ _ _)
      exact actualSymBlock_supported H hH _ _ _ _ (eFix _ _ e1) (eFix _ _ e1) (eFix _ _ e2) (eFix _ _ e2)
    · rw [dif_neg h]
      let s := pick q q' h
      change H*actualC1Cross α u q q' s.r s.s s.r' s.s'*H=_
      unfold actualC1Cross
      apply support_finite_sum
      intro i _
      apply support_finite_sum
      intro i' _
      apply support_finite_sum
      intro j _
      apply support_finite_sum
      intro j' _
      let a := wordDouble α s.r s.r' (u q s.r i) (u q' s.r' i')
      let b := wordDouble α s.s s.s' (u q s.s j) (u q' s.s' j')
      have ea : a∈actualTestSpace α S u (q,s.r,s.s,i,j) := by
        rw [actualTestSpace,if_pos ⟨s.hr,s.hs,s.hn⟩]
        exact Submodule.mem_sup_left (markedLine_double_fst _ _ _ s.hrr _ _)
      have ea' : a∈actualTestSpace α S u (q',s.r',s.s',i',j') := by
        rw [actualTestSpace,if_pos ⟨s.hr',s.hs',s.hn'⟩]
        exact Submodule.mem_sup_left (markedLine_double_snd _ _ _ s.hrr _ _)
      have eb : b∈actualTestSpace α S u (q,s.r,s.s,i,j) := by
        rw [actualTestSpace,if_pos ⟨s.hr,s.hs,s.hn⟩]
        exact Submodule.mem_sup_right (markedLine_double_fst _ _ _ s.hss _ _)
      have eb' : b∈actualTestSpace α S u (q',s.r',s.s',i',j') := by
        rw [actualTestSpace,if_pos ⟨s.hr',s.hs',s.hn'⟩]
        exact Submodule.mem_sup_right (markedLine_double_snd _ _ _ s.hss _ _)
      exact actualSymBlock_supported H hH _ _ _ _ (eFix _ _ ea) (eFix _ _ ea') (eFix _ _ eb) (eFix _ _ eb')
  have e' := congrArg Matrix.conjTranspose e
  simp only [Matrix.conjTranspose_mul,(show Hᴴ=H from hH),← Matrix.mul_assoc] at e'
  change H*symmetricPart (assembleC1 α S u pick)*H=_
  unfold symmetricPart
  apply support_smul
  rw [Matrix.mul_add,Matrix.add_mul,e,e']

#print axioms assembleC1_supported
end
end LeanSuite.PPTSlot
