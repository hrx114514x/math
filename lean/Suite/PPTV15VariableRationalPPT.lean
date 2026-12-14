import Suite.PPTV15VariablePPTCompletion
import Suite.PPTV15RationalAssembly
import Suite.PPTV15VariableSupportClosure

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A B : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀

theorem restrictedLocal_entries_rat (J : Q→R→Finset F) (P : L→Matrix D D ℂ)
    (hP : ∀ p, EntryRat (P p)) (p : L) :
    EntryRat (restrictLocalProjectors J P p) := by
  classical
  intro i j
  unfold restrictLocalProjectors
  split_ifs
  · exact hP p i j
  · exact coeffRat_zero

/-- Complete verified finite rational/PPT test correction with the
original variable subsets of labels. It constructs the true
positive matrix for every sufficiently small rational t, with
rational entries and no inactive-label support. -/
theorem variable_rational_ppt_test_completion (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (huU : ∀ q r i, u q r i∈U q r i)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (J : Q→R→Finset F) (hn : ∀ q r, (J q r).Nonempty)
    (hz : ∀ q r i, i∉J q r → u q r i=0)
    (ar : ∀ i, CoeffRat (α i)) (ur : ∀ q r j i, CoeffRat (u q r j i))
    (b₀ : Q→L₀→L₀→B→D→ℚ)
    (bspan : ∀ q p p', Submodule.span ℂ (Set.range (fun i d => (b₀ q p p' i d:ℂ))) =
      restrictLabelSpaces J (fullTestSpace α S U) (q,p) ⊓ restrictLabelSpaces J (fullTestSpace α S U) (q,p'))
    (V : L→Type) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (E : ∀ a : L, Matrix D (V a) ℚ)
    (hE : ∀ a, Function.Injective fun v : V a→ℚ => E a*ᵥv)
    (hSpan : ∀ a v, v∈fullTestSpace α S U a → ∃ c : V a→ℂ, cplxRatBasis (E a)*ᵥc=v) :
    ∃ pick : ∀ q q', q≠q' → ChosenSlots S q q',
      let P := labelProjector (restrictLocalProjectors J (fun a => cplxRat (rationalGramProj (E a))))
      let C0 := realGroupedC0 (fun q p p' i d => (b₀ q p p' i d:ℂ))
      let C1 := symmetricPart (assembleC1 α S u pick)
      ∃ M₀ : ℕ, 0<M₀ ∧ ∃ ε : ℝ, 0<ε ∧ ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε →
        let C := C1+(((t:ℝ)^3:ℝ):ℂ)•P+(((M₀:ℝ)/(t:ℝ)^3:ℝ):ℂ)•C0
        C.PosSemidef ∧ ptWord C=C ∧ ptLabel C=C ∧ LabelMatrixSupport J C ∧
          entryMass C ≤ (entryMass C1+entryMass P+(M₀:ℝ)*entryMass C0)/(t:ℝ)^3 ∧
          ∃ A₀ : Matrix (L×D) (L×D) ℚ, cplxRat A₀=C := by
  have rr {x : ℂ} (h : CoeffRat x) : star x=x := by
    obtain ⟨q,rfl⟩ := h
    simp
  obtain ⟨pick,_⟩ := actual_slot_selection S four
  obtain ⟨refs,hrefs⟩ := actual_references S four
  let k : F := Classical.choice ‹Nonempty F›
  let P0 := fun a => cplxRat (rationalGramProj (E a))
  have hP (a : L) := rational_basis_projection_complex (E a) (hE a)
  have hf (a : L) (v : D→ℂ) (hv : v∈fullTestSpace α S U a) : P0 a*ᵥv=v := by
    obtain ⟨c,rfl⟩ := hSpan a v hv
    exact rationalProj_fixes_complex_span (E a) (hE a) c
  obtain ⟨M₀,hM,ε,he,h⟩ := variable_ppt_test_completion α S u U huU four hu J hn hz
    (fun i => rr (ar i)) (fun q r j i => rr (ur q r j i)) pick refs hrefs k
    (fun q p p' i d => (b₀ q p p' i d:ℂ)) (by intros; simp)
    P0 (fun a => (hP a).1) (fun a => cplxRat_entries_real _) (fun a => (hP a).2) hf bspan
  refine ⟨pick,M₀,hM,ε,he,fun t ht hte => ?_⟩
  obtain ⟨p0,_,pw,pl,bound⟩ := h (t:ℝ) ht hte
  refine ⟨p0,pw,pl,?_,bound,?_⟩
  · refine variableCompletion_labelSupport α S u J hz pick P0 (fullTestSpace α S U)
      (fun q p p' i d => (b₀ q p p' i d:ℂ)) ?_ _ _
    intro q p p' i
    rw [← bspan]
    exact Submodule.subset_span ⟨i,rfl⟩
  · apply entryRat_exists_matrix
    have rP := labelProjector_entryRat
      (restrictLocalProjectors J P0) (restrictedLocal_entries_rat J P0 (fun a => cplxRat_entryRat _))
    have rC0 := realGroupedC0_entryRat
      (fun q p p' i d => (b₀ q p p' i d:ℂ)) (fun q p p' i d => ⟨b₀ q p p' i d,rfl⟩)
    have rC1 := entryRat_symmetricPart (assembleC1_entryRat α S u pick ar ur)
    have c3 : CoeffRat (((t:ℝ)^3:ℝ):ℂ) := ⟨t^3,by push_cast; simp⟩
    have cN : CoeffRat (((M₀:ℝ)/(t:ℝ)^3:ℝ):ℂ) := ⟨(M₀:ℚ)/t^3,by push_cast; simp⟩
    exact entryRat_add (entryRat_add rC1 (entryRat_smul rP c3)) (entryRat_smul rC0 cN)

#print axioms variable_rational_ppt_test_completion
end
end LeanSuite.PPTSlot
