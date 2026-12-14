import Suite.PPTV15ConstructedSupport
import Suite.PPTV15GramSupport
import Suite.PPTV15ComplexProjector
import Suite.PPTV15CompletionNorm

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L" => Q × R × R × F × F

/-- Exact positive completion on the full label spaces, with support
and actual kernel positivity both discharged. The O(t⁻³) bound is
uniform with an explicit constant. This theorem concerns positivity
of the completion, not partial transpose or rationality of chosen
complex bases. -/
theorem positive_full_test_completion (α : A→ℂ) (S : Q→Finset R)
    (u : Q→R→F→A→ℂ) (U : Q→R→F→Submodule ℂ (A→ℂ))
    (huU : ∀ q r i, u q r i∈U q r i)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (refs : Q→R) (hrefs : ∀ q, refs q∈S q) (k : F) :
    let P := labelProjector (fun a : L => actualSubspaceProjector (fullTestSpace α S U a))
    let C0 := groupedGram (fun q p => fullTestSpace α S U (q,p))
    let C1 := symmetricPart (assembleC1 α S u pick)
    ∃ M₀ : ℕ, 0<M₀ ∧ ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t≤ε →
      let C := C1 + ((t^3:ℝ):ℂ) • P + (((M₀:ℝ)/t^3:ℝ):ℂ) • C0
      C.PosSemidef ∧ entryMass C ≤ (entryMass C1+entryMass P+(M₀:ℝ)*entryMass C0)/t^3 := by
  dsimp only
  let P := fun a : L => actualSubspaceProjector (fullTestSpace α S U a)
  have hP : ∀ a, (P a).IsHermitian := fun a => actualSubspaceProjector_hermitian _
  have hPP : ∀ a, P a*P a=P a := fun a => actualSubspaceProjector_idempotent _
  have hFix : ∀ a v, v∈fullTestSpace α S U a → P a*ᵥv=v :=
    fun a v h => (actualSubspaceProjector_fixes_iff (fullTestSpace α S U a) v).mpr h
  have s0 := groupedGram_supported (fun q p => fullTestSpace α S U (q,p)) P hP
    (fun q a v h => hFix (q,a) v h)
  have s1 := assembleC1_supported α S u U huU pick P hP hFix
  obtain ⟨M₀,hM,ε,he,h⟩ := constructed_psd_completion α S u U huU four hu pick refs hrefs k
    (labelProjector P) (labelProjector_hermitian P hP) (labelProjector_idempotent P hPP) s0 s1
  exact ⟨M₀,hM,min ε 1,lt_min he (by norm_num),fun t ht htε =>
    ⟨h t ht (htε.trans (min_le_left _ _)),
      completion_entry_norm _ _ _ _ t ht (htε.trans (min_le_right _ _))⟩⟩

#print axioms positive_full_test_completion
end
end LeanSuite.PPTSlot
