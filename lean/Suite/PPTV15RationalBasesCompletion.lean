import Suite.PPTV15TruePPTCompletion
import Suite.PPTV15RationalComplexSpan
import Suite.PPTV15ChooseSlots

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A B : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀

theorem cplxRat_entries_real (X : Matrix D D ℚ) : EntryReal (cplxRat X) := by
  intro i j
  simp [cplxRat]

/-- Canonical PPT completion from explicit rational spanning data.
The projectors and slot choices are constructed internally. This
checks the positivity and two-PT symmetry of the original finite
completion from its input basis data; the final rational-output
certificate for all coefficients is separate. -/
theorem ppt_completion_from_rational_bases (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (huU : ∀ q r i, u q r i∈U q r i)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (ar : ∀ i, star (α i)=α i) (ur : ∀ q r j i, star (u q r j i)=u q r j i)
    (b₀ : Q→L₀→L₀→B→D→ℚ)
    (bspan : ∀ q p p', Submodule.span ℂ (Set.range (fun i d => (b₀ q p p' i d:ℂ))) =
      fullTestSpace α S U (q,p) ⊓ fullTestSpace α S U (q,p'))
    (J : L→Type) [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)]
    (E : ∀ a : L, Matrix D (J a) ℚ)
    (hE : ∀ a, Function.Injective fun v : J a→ℚ => E a*ᵥv)
    (hSpan : ∀ a v, v∈fullTestSpace α S U a → ∃ c : J a→ℂ, cplxRatBasis (E a)*ᵥc=v) :
    ∃ pick : ∀ q q', q≠q' → ChosenSlots S q q',
      let P := labelProjector (fun a => cplxRat (rationalGramProj (E a)))
      let C0 := realGroupedC0 (fun q p p' i d => (b₀ q p p' i d:ℂ))
      let C1 := symmetricPart (assembleC1 α S u pick)
      ∃ M₀ : ℕ, 0<M₀ ∧ ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t≤ε →
        let C := C1+((t^3:ℝ):ℂ)•P+(((M₀:ℝ)/t^3:ℝ):ℂ)•C0
        C.PosSemidef ∧ EntryReal C ∧ ptWord C=C ∧ ptLabel C=C ∧
          entryMass C ≤ (entryMass C1+entryMass P+(M₀:ℝ)*entryMass C0)/t^3 := by
  obtain ⟨pick,_⟩ := actual_slot_selection S four
  obtain ⟨refs,hrefs⟩ := actual_references S four
  let k : F := Classical.choice ‹Nonempty F›
  refine ⟨pick,?_⟩
  let P0 := fun a => cplxRat (rationalGramProj (E a))
  have hP (a : L) := rational_basis_projection_complex (E a) (hE a)
  exact true_ppt_test_completion α S u U huU four hu ar ur pick refs hrefs k
    (fun q p p' i d => (b₀ q p p' i d:ℂ)) (by intros; simp) bspan P0
    (fun a => (hP a).1) (fun a => cplxRat_entries_real _) (fun a => (hP a).2)
    (fun a v hv => by
      obtain ⟨c,rfl⟩ := hSpan a v hv
      exact rationalProj_fixes_complex_span (E a) (hE a) c)

#print axioms ppt_completion_from_rational_bases
end
end LeanSuite.PPTSlot
