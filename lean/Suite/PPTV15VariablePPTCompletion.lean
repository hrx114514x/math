import Suite.PPTV15PaddedSupport
import Suite.PPTV15TruePPTCompletion

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A B : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀
local notation "Z" => L×D→ℂ

/-- Genuine variable-subset finite PPT completion. Only label indices
in each J_{qr} contribute to the original geometric spaces, overlap
Gram kernel, and the t³ correction. The padded algebra is used only
as a proof of positivity, with exact unselected-label support. -/
theorem variable_ppt_test_completion (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (huU : ∀ q r i, u q r i∈U q r i)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (J : Q→R→Finset F) (hn : ∀ q r, (J q r).Nonempty)
    (hz : ∀ q r i, i∉J q r → u q r i=0)
    (ar : ∀ i, star (α i)=α i) (ur : ∀ q r j i, star (u q r j i)=u q r j i)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (refs : Q→R) (hrefs : ∀ q, refs q∈S q) (k : F)
    (b : Q→L₀→L₀→B→D→ℂ) (br : ∀ q p p' j d, star (b q p p' j d)=b q p p' j d)
    (P0 : L→Matrix D D ℂ) (hP : ∀ a, (P0 a).IsHermitian)
    (Pr : ∀ a, EntryReal (P0 a)) (hPP : ∀ a, P0 a*P0 a=P0 a)
    (hFix : ∀ a v, v∈fullTestSpace α S U a → P0 a*ᵥv=v) :
    let K := restrictLabelSpaces J (fullTestSpace α S U)
    (∀ q p p', Submodule.span ℂ (Set.range (b q p p'))=K (q,p)⊓K (q,p')) →
    let P := labelProjector (restrictLocalProjectors J P0)
    let C0 := realGroupedC0 b
    let C1 := symmetricPart (assembleC1 α S u pick)
    ∃ M₀ : ℕ, 0<M₀ ∧ ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t≤ε →
      let C := C1 + ((t^3:ℝ):ℂ) • P + (((M₀:ℝ)/t^3:ℝ):ℂ) • C0
      C.PosSemidef ∧ EntryReal C ∧ ptWord C=C ∧ ptLabel C=C ∧
        entryMass C ≤ (entryMass C1+entryMass P+(M₀:ℝ)*entryMass C0)/t^3 := by
  dsimp only
  intro bspan
  classical
  let K := restrictLabelSpaces J (fullTestSpace α S U)
  let P1 := restrictLocalProjectors J P0
  let P := labelProjector P1
  let C0 := realGroupedC0 b
  let C1 := symmetricPart (assembleC1 α S u pick)
  have h1 (a : L) : (P1 a).IsHermitian := by
    by_cases he : allowedMarkLabel J a <;> simp [P1,restrictLocalProjectors,he,hP]
  have h2 (a : L) : P1 a*P1 a=P1 a := by
    by_cases he : allowedMarkLabel J a <;> simp [P1,restrictLocalProjectors,he,hPP]
  have er1 (a : L) : EntryReal (P1 a) := by
    by_cases he : allowedMarkLabel J a
    · simpa [P1,restrictLocalProjectors,he] using Pr a
    · intro i j
      simp [P1,restrictLocalProjectors,he]
  have f1 (a : L) (v : D→ℂ) (hv : v∈K a) : P1 a*ᵥv=v := by
    by_cases he : allowedMarkLabel J a
    · rw [show P1 a=P0 a by simp [P1,restrictLocalProjectors,he]]
      exact hFix a v (by simpa [K,restrictLabelSpaces,he] using hv)
    · have ee : v=0 := by simpa [K,restrictLabelSpaces,he] using hv
      subst v
      simp
  have s0 : P*C0*P=C0 := by
    refine realGroupedC0_supported (fun q p => K (q,p)) b ?_ P1 h1 ?_
    · intro q p p' i
      rw [← bspan]
      exact Submodule.subset_span ⟨i,rfl⟩
    · intro q p v hv
      exact f1 (q,p) v hv
  have s1 : P*C1*P=C1 := actualC1_variable_label_support_projector α S u U huU J hz pick P0 hP hFix
  have hk (z : Z) (hcz : C0*ᵥz=0) : 0≤LeanSuite.GlueV10.form C1 z z := by
    have hA : WithinTestAgreement (restrictLabelSpaces J (actualTestSpace α S u)) z := by
      rintro ⟨q,p⟩ ⟨q',p'⟩ v h hp hp'
      change q=q' at h
      subst q'
      have sub (p : L) : restrictLabelSpaces J (actualTestSpace α S u) p≤K p := by
        unfold K restrictLabelSpaces
        split_ifs
        · exact actualTestSpace_le_fullTestSpace α S u U huU p
        · exact le_rfl
      have e := realGroupedC0_kernel (fun q p => K (q,p)) b bspan z hcz q p p' v
        ⟨sub (q,p) hp,sub (q,p') hp'⟩
      have flip (x y : D→ℂ) : star (star x ⬝ᵥ y)=star y ⬝ᵥ x :=
        (Matrix.star_dotProduct (v := y) (w := x)).symm
      simpa only [testEval,LinearMap.coe_mk,AddHom.coe_mk,flip] using congrArg star e
    have he := variableLabel_C1_positive α S u four hu J hn hz pick refs hrefs k z hA
    rwa [form_symmetricPart_nonneg _ _ he]
  obtain ⟨M₀,hM,ε,he,hps⟩ := supported_positive_completion P C0 C1
    (labelProjector_hermitian P1 h1) (labelProjector_idempotent P1 h2)
    (realGroupedC0_pos b) (symmetricPart_hermitian _) s0 s1 hk
  refine ⟨M₀,hM,min ε 1,lt_min he (by norm_num),fun t ht htε => ?_⟩
  have ps := hps t ht (htε.trans (min_le_left _ _))
  have r1 : EntryReal C1 := entryReal_symmetricPart (assembleC1_entries_real α S u pick ar ur)
  have rr := entryReal_add (entryReal_add r1
      (entryReal_smul (labelProjector_entryReal P1 er1) ((t^3:ℝ):ℂ) (by simp)))
      (entryReal_smul (realGroupedC0_entryReal b br) (((M₀:ℝ)/t^3:ℝ):ℂ) (by simp))
  have p1 : ptWord C1=C1 := by
    simp only [C1,symmetricPart,ptWord_smul,ptWord_add,ptWord_conjTranspose,assembleC1_ptWord α S u pick ar ur]
  have ⟨pW,pL⟩ := real_completion_both_pt P C0 C1 _ _ ps.isHermitian rr
    (labelProjector_ptWord P1 h1 er1) (realGroupedC0_ptWord b br) p1
  exact ⟨ps,rr,pW,pL,completion_entry_norm _ _ _ _ t ht (htε.trans (min_le_right _ _))⟩

#print axioms variable_ppt_test_completion
end
end LeanSuite.PPTSlot
