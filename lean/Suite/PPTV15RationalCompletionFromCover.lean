import Suite.PPTV15RationalMarkedSummands
import Suite.PPTV15RationalLabelBases
import Suite.PPTV15VariableRationalPPT

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀

/-- Complete finite rational correction directly from the original
old rational subspaces and slot cover. Rational anchor summands,
full labeled bases, and overlap basis data are all selected within
Lean; none is an extra input to the conclusion. -/
theorem rational_completion_from_slot_cover (a : A→ℚ) (S : Q→Finset R) (J : Q→R→Finset F)
    (U : F→Submodule ℂ (A→ℂ)) (hU : ∀ i, RationalColumnSpan (U i))
    (four : ∀ q, (S q).card=4) (hn : ∀ q r, (J q r).Nonempty)
    (cover : ∀ q r, r∈S q → (fun d => (a d:ℂ))∈⨆ i∈J q r,U i) :
    ∃ u : Q→R→F→A→ℂ, (∀ q r i, u q r i∈U i) ∧
    ∃ pick : ∀ q q', q≠q' → ChosenSlots S q q',
    ∃ P C0 : Matrix (L×D) (L×D) ℂ,
    let C1 := symmetricPart (assembleC1 (fun d => (a d:ℂ)) S u pick)
    ∃ M₀ : ℕ, 0<M₀ ∧ ∃ ε : ℝ, 0<ε ∧ ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε →
      let C := C1+(((t:ℝ)^3:ℝ):ℂ)•P+(((M₀:ℝ)/(t:ℝ)^3:ℝ):ℂ)•C0
      C.PosSemidef ∧ ptWord C=C ∧ ptLabel C=C ∧ LabelMatrixSupport J C ∧
        entryMass C ≤ (entryMass C1+entryMass P+(M₀:ℝ)*entryMass C0)/(t:ℝ)^3 ∧
        ∃ A₀ : Matrix (L×D) (L×D) ℚ, cplxRat A₀=C := by
  classical
  let α : A→ℂ := fun d => (a d:ℂ)
  have hu (q : Q) (r : R) : ∃ u : F→A→ℚ, (∀ i, (fun d => (u i d:ℂ))∈U i) ∧
      (∀ i, i∉J q r → u i=0) ∧ (r∈S q → ∑ i,u i=a) := by
    by_cases h : r∈S q
    · obtain ⟨u,hU,hZ,hS⟩ := rational_marked_summands U hU (J q r) a (cover q r h)
      exact ⟨u,hU,hZ,fun _ => hS⟩
    · refine ⟨0,fun i => ?_,fun _ _ => rfl,fun e => (h e).elim⟩
      change (fun _ : A => ((0:ℚ):ℂ))∈U i
      rw [show (fun _ : A => ((0:ℚ):ℂ))=0 from funext (fun _ => by simp)]
      exact (U i).zero_mem
  choose urat urU urZ urS using hu
  let u (q : Q) (r : R) (i : F) (d : A) := (urat q r i d:ℂ)
  have huS (q : Q) (r : R) (hr : r∈S q) : ∑ i,u q r i=α := by
    ext d
    have h := congrArg (fun z : ℚ => (z:ℂ)) (congrFun (urS q r hr) d)
    simpa only [Finset.sum_apply,Rat.cast_sum] using h
  have ar (d : A) : CoeffRat (α d) := ⟨a d,rfl⟩
  obtain ⟨hB,b,hb⟩ := rational_label_and_overlap_choices α ar S J (fun _ _ i => U i) (fun _ _ i => hU i)
  choose n E hi hE using hB
  have hz (q : Q) (r : R) (i : F) (h : i∉J q r) : u q r i=0 := by
    ext d
    simp [u,urZ q r i h]
  obtain ⟨pick,h⟩ := variable_rational_ppt_test_completion α S u (fun _ _ i => U i) urU four huS J hn hz
    ar (fun q r i d => ⟨urat q r i d,rfl⟩) b hb (fun p => Fin (n p)) E hi hE
  exact ⟨u,urU,pick,_,_,h⟩

#print axioms rational_completion_from_slot_cover
end
end LeanSuite.PPTSlot
