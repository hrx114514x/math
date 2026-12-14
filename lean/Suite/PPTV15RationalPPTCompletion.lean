import Suite.PPTV15RationalAssembly

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A B : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀

/-- Real rational basis input yields the exact rational Laurent
completion in the manuscript, for every sufficiently small positive
rational parameter, with both PPT symmetries and its uniform norm.
The spanning and independent basis data for the finite test labels
are supplied explicitly. -/
theorem rational_ppt_test_completion (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (huU : ∀ q r i, u q r i∈U q r i)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (ar : ∀ i, CoeffRat (α i)) (ur : ∀ q r j i, CoeffRat (u q r j i))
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
      ∃ M₀ : ℕ, 0<M₀ ∧ ∃ ε : ℝ, 0<ε ∧ ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε →
        let C := C1+(((t:ℝ)^3:ℝ):ℂ)•P+(((M₀:ℝ)/(t:ℝ)^3:ℝ):ℂ)•C0
        C.PosSemidef ∧ ptWord C=C ∧ ptLabel C=C ∧
          entryMass C ≤ (entryMass C1+entryMass P+(M₀:ℝ)*entryMass C0)/(t:ℝ)^3 ∧
          ∃ A₀ : Matrix (L×D) (L×D) ℚ, cplxRat A₀=C := by
  have rr {x : ℂ} (h : CoeffRat x) : star x=x := by
    obtain ⟨q,rfl⟩ := h
    simp
  obtain ⟨pick,M₀,hM,ε,he,h⟩ := ppt_completion_from_rational_bases α S u U huU four hu
    (fun i => rr (ar i)) (fun q r j i => rr (ur q r j i)) b₀ bspan J E hE hSpan
  refine ⟨pick,M₀,hM,ε,he,fun t ht hte => ?_⟩
  obtain ⟨p0,_,pw,pl,bound⟩ := h (t:ℝ) ht hte
  refine ⟨p0,pw,pl,bound,?_⟩
  apply entryRat_exists_matrix
  have rP := labelProjector_entryRat
    (fun a => cplxRat (rationalGramProj (E a))) (fun a => cplxRat_entryRat _)
  have rC0 := realGroupedC0_entryRat
    (fun q p p' i d => (b₀ q p p' i d:ℂ)) (fun q p p' i d => ⟨b₀ q p p' i d,rfl⟩)
  have rC1 := entryRat_symmetricPart (assembleC1_entryRat α S u pick ar ur)
  have c3 : CoeffRat (((t:ℝ)^3:ℝ):ℂ) := ⟨t^3,by push_cast; simp⟩
  have cN : CoeffRat (((M₀:ℝ)/(t:ℝ)^3:ℝ):ℂ) := ⟨(M₀:ℚ)/t^3,by push_cast; simp⟩
  exact entryRat_add (entryRat_add rC1 (entryRat_smul rP c3)) (entryRat_smul rC0 cN)

#print axioms rational_ppt_test_completion
end
end LeanSuite.PPTSlot
