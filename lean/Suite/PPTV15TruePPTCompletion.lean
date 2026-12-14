import Suite.PPTV15RealGrouped
import Suite.PPTV15RealAssembly
import Suite.PPTV15ConstructedSupport
import Suite.PPTV15CompletionNorm

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

section gram
variable {Q L F D : Type} [Fintype Q] [Fintype L] [Fintype F]
variable [DecidableEq Q] [DecidableEq L]

theorem realGroupedC0_entryReal (b : Q→L→L→F→D→ℂ)
    (hb : ∀ q a a' j d, star (b q a a' j d)=b q a a' j d) :
    EntryReal (realGroupedC0 b) := by
  unfold realGroupedC0 gramFamily
  apply entryReal_sum
  rintro ⟨q,a,a',k⟩ _
  have he (p : (Q×L)×D) :
      star (overlapDifference (q,a) (q,a') (b q a a' k) p) =
        overlapDifference (q,a) (q,a') (b q a a' k) p := by
    simp only [overlapDifference]
    split_ifs <;> simp [star_sub,hb]
  intro i j
  simp only [gramRankOne,star_mul',star_star,he] <;> ring

theorem labelProjector_entryReal (P : Q×L→Matrix D D ℂ) (h : ∀ a, EntryReal (P a)) :
    EntryReal (labelProjector P) := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  simp only [labelProjector,Matrix.of_apply]
  split_ifs <;> simp [h _ _ _]

theorem labelProjector_ptWord (P : Q×L→Matrix D D ℂ)
    (h : ∀ a, (P a).IsHermitian) (hr : ∀ a, EntryReal (P a)) :
    ptWord (labelProjector P)=labelProjector P := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [ptWord,labelProjector,Matrix.of_apply]
  split_ifs
  · have e := congrFun (congrFun (show (P a)ᴴ=P a from h a) i) j
    simpa only [Matrix.conjTranspose_apply,hr a j i] using e
  · rfl
end gram

variable {Q R F A B : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀
local notation "Z" => L×D→ℂ

/-- Actual PPT completion on all full label spaces. The only extra
inputs over the defining test data are concrete real spanning vectors
of their intersections and real Hermitian idempotent local projectors.
The C0 kernel, C1 positivity, support, norm, and both partial transpose
identities are proved rather than assumed. -/
theorem true_ppt_test_completion (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (huU : ∀ q r i, u q r i∈U q r i)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (ar : ∀ i, star (α i)=α i) (ur : ∀ q r j i, star (u q r j i)=u q r j i)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (refs : Q→R) (hrefs : ∀ q, refs q∈S q) (k : F)
    (b : Q→L₀→L₀→B→D→ℂ) (br : ∀ q p p' j d, star (b q p p' j d)=b q p p' j d)
    (bspan : ∀ q p p', Submodule.span ℂ (Set.range (b q p p')) =
      fullTestSpace α S U (q,p) ⊓ fullTestSpace α S U (q,p'))
    (P0 : L→Matrix D D ℂ) (hP : ∀ a, (P0 a).IsHermitian)
    (Pr : ∀ a, EntryReal (P0 a)) (hPP : ∀ a, P0 a*P0 a=P0 a)
    (hFix : ∀ a v, v∈fullTestSpace α S U a → P0 a*ᵥv=v) :
    let P := labelProjector P0
    let C0 := realGroupedC0 b
    let C1 := symmetricPart (assembleC1 α S u pick)
    ∃ M₀ : ℕ, 0<M₀ ∧ ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t≤ε →
      let C := C1 + ((t^3:ℝ):ℂ) • P + (((M₀:ℝ)/t^3:ℝ):ℂ) • C0
      C.PosSemidef ∧ EntryReal C ∧ ptWord C=C ∧ ptLabel C=C ∧
        entryMass C ≤ (entryMass C1+entryMass P+(M₀:ℝ)*entryMass C0)/t^3 := by
  dsimp only
  let P := labelProjector P0
  let C0 := realGroupedC0 b
  let C1 := symmetricPart (assembleC1 α S u pick)
  have s0 : P*C0*P=C0 := by
    refine realGroupedC0_supported (fun q a => fullTestSpace α S U (q,a)) b ?_ P0 hP ?_
    · intro q a a' i
      rw [← bspan]
      exact Submodule.subset_span ⟨i,rfl⟩
    · intro q a v hv
      exact hFix (q,a) v hv
  have s1 : P*C1*P=C1 := assembleC1_supported α S u U huU pick P0 hP hFix
  have hc (z : Z) (hz : C0*ᵥ z=0) : 0 ≤ LeanSuite.GlueV10.form C1 z z := by
    have hA : WithinTestAgreement (actualTestSpace α S u) z := by
      rintro ⟨q,p⟩ ⟨q',p'⟩ v h hp hp'
      change q=q' at h
      subst q'
      have e := realGroupedC0_kernel (fun q a => fullTestSpace α S U (q,a)) b bspan z hz q p p' v
        ⟨actualTestSpace_le_fullTestSpace α S u U huU (q,p) hp,
          actualTestSpace_le_fullTestSpace α S u U huU (q,p') hp'⟩
      have flip (x y : D→ℂ) : star (star x ⬝ᵥ y)=star y ⬝ᵥ x :=
        (Matrix.star_dotProduct (v := y) (w := x)).symm
      simpa only [testEval,LinearMap.coe_mk,AddHom.coe_mk,flip] using congrArg star e
    have he := assembleC1_positive_on_kernel α S u four hu pick refs hrefs k z hA
    rwa [form_symmetricPart_nonneg _ _ he]
  obtain ⟨M₀,hM,ε,he,hps⟩ := supported_positive_completion P C0 C1
    (labelProjector_hermitian P0 hP) (labelProjector_idempotent P0 hPP)
    (realGroupedC0_pos b) (symmetricPart_hermitian _) s0 s1 hc
  refine ⟨M₀,hM,min ε 1,lt_min he (by norm_num),fun t ht htε => ?_⟩
  have ps := hps t ht (htε.trans (min_le_left _ _))
  have r1 : EntryReal C1 := entryReal_symmetricPart (assembleC1_entries_real α S u pick ar ur)
  have rr := entryReal_add (entryReal_add r1
      (entryReal_smul (labelProjector_entryReal P0 Pr) ((t^3:ℝ):ℂ) (by simp)))
      (entryReal_smul (realGroupedC0_entryReal b br) (((M₀:ℝ)/t^3:ℝ):ℂ) (by simp))
  have p1 : ptWord C1=C1 := by
    simp only [C1,symmetricPart,ptWord_smul,ptWord_add,ptWord_conjTranspose,assembleC1_ptWord α S u pick ar ur]
  have ⟨pW,pL⟩ := real_completion_both_pt P C0 C1 _ _ ps.isHermitian rr
    (labelProjector_ptWord P0 hP Pr) (realGroupedC0_ptWord b br) p1
  exact ⟨ps,rr,pW,pL,completion_entry_norm _ _ _ _ t ht (htε.trans (min_le_right _ _))⟩

#print axioms true_ppt_test_completion
end
end LeanSuite.PPTSlot
