import Suite.PPTV15C1PT
import Suite.PPTV15ConstructedCompletion

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

section real
variable {D : Type}
local notation "M" => Matrix D D ℂ

def EntryReal (X : M) : Prop := ∀ i j, star (X i j)=X i j

theorem entryReal_add {X Y : M} (hx : EntryReal X) (hy : EntryReal Y) :
    EntryReal (X+Y) := by intro i j; simp only [Matrix.add_apply,star_add,hx i j,hy i j]

theorem entryReal_smul {X : M} (hx : EntryReal X) (c : ℂ) (hc : star c=c) :
    EntryReal (c•X) := by
  intro i j
  simp only [Matrix.smul_apply,smul_eq_mul,star_mul',hc,hx i j]

theorem entryReal_sum {I : Type} (s : Finset I) (f : I→M)
    (h : ∀ i∈s, EntryReal (f i)) : EntryReal (∑ i∈s, f i) := by
  intro i j
  simp only [Matrix.sum_apply,star_sum]
  exact Finset.sum_congr rfl (fun k hk => h k hk i j)

theorem entryReal_conjTranspose {X : M} (h : EntryReal X) : EntryReal Xᴴ := by
  intro i j
  simp only [Matrix.conjTranspose_apply,star_star,h j i]

theorem entryReal_symmetricPart {X : M} (h : EntryReal X) :
    EntryReal (symmetricPart X) :=
  entryReal_smul (entryReal_add h (entryReal_conjTranspose h)) _ half_star
end real

variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]

theorem assembleC1_entries_real (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (ha : ∀ i, star (α i)=α i) (hu : ∀ q r j i, star (u q r j i)=u q r j i) :
    EntryReal (assembleC1 α S u pick) := by
  classical
  unfold assembleC1
  apply entryReal_sum
  intro q _
  apply entryReal_sum
  intro q' _
  by_cases h : q=q'
  · subst q'
    rw [dif_pos rfl]
    unfold actualC1Diag
    apply entryReal_sum
    intro r _
    apply entryReal_sum
    intro s _
    apply entryReal_smul
    · apply entryReal_sum
      intro i _
      apply entryReal_sum
      intro j _
      exact actualSymBlock_entries_real _ _ _ _
        (wordReplace_real _ _ _ ha (hu q r i)) (wordReplace_real _ _ _ ha (hu q s j))
    · rw [star_div₀,star_one]
      have e : star (12:ℂ)=12 := by norm_num
      rw [e]
  · rw [dif_neg h]
    let z := pick q q' h
    change EntryReal (actualC1Cross _ _ q q' z.r z.s z.r' z.s')
    unfold actualC1Cross
    apply entryReal_sum
    intro i _
    apply entryReal_sum
    intro i' _
    apply entryReal_sum
    intro j _
    apply entryReal_sum
    intro j' _
    exact actualSymBlock_entries_real _ _ _ _
      (wordDouble_real _ _ _ _ _ ha (hu q z.r i) (hu q' z.r' i'))
      (wordDouble_real _ _ _ _ _ ha (hu q z.s j) (hu q' z.s' j'))

#print axioms assembleC1_entries_real
end
end LeanSuite.PPTSlot
