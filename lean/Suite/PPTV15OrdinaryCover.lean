import Suite.PPTV15Compatible

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R A B F : Type} [Fintype R] [Fintype B] [Fintype F]
variable [DecidableEq R] [DecidableEq F] [Nonempty F]
variable [AddCommGroup A] [Module ℂ A]
local notation "H" => R×R×F×F

def AllTests (α : A) (U : F→Submodule ℂ A) :=
  { q : Finset R × (R→Finset F) // q.1.card=4 ∧ ∀ r∈q.1, α∈⨆ i∈q.2 r, U i }

noncomputable instance testFintype (α : A) (U : F→Submodule ℂ A) : Fintype (AllTests (R:=R) α U : Type) := by
  classical
  unfold AllTests
  infer_instance

def validOrdinaryLabel (α : A) (U : F→Submodule ℂ A) (q : AllTests (R:=R) α U) (p : H) : Prop :=
  p.1∈q.val.1 ∧ p.2.1∈q.val.1 ∧ p.1≠p.2.1 ∧ p.2.2.1∈q.val.2 p.1 ∧ p.2.2.2∈q.val.2 p.2.1

def ordinaryFirst (α : A) (U : F→Submodule ℂ A) (p : H) :
    Submodule ℂ ((AllTests (R:=R) α U × H)→ℂ) := by
  classical
  exact Submodule.span ℂ { w | ∃ q : AllTests (R:=R) α U, validOrdinaryLabel α U q p ∧ w=Pi.single (q,p) 1 }

def ordinaryAnchor (α : A) (U : F→Submodule ℂ A) (q : AllTests (R:=R) α U) : (AllTests (R:=R) α U×H)→ℂ := by
  classical
  exact ∑ p : H, if validOrdinaryLabel α U q p then Pi.single (q,p) 1 else 0

def ordinaryActive (P : F→Matrix B B ℂ) (v : Tensor R B) (p : H) : Prop :=
  slotAct p.2.1 (P p.2.2.2) (slotAct p.1 (P p.2.2.1) v)≠0

/-- Exact ordinary-type coverage from the full universal family of
tests. As in the source, the test q may depend on the arbitrary
nonzero Bob tensor, while the family of tests itself is fixed. -/
theorem ordinary_exact_almostcover (P : F→Matrix B B ℂ) (U : F→Submodule ℂ A)
    (α : A) (v : Tensor R B) (hv : v≠0)
    (cover : ∀ y : B→ℂ, y≠0 → α∈⨆ i, ⨆ (_ : P i*ᵥy≠0), U i)
    (count : Fintype.card R=64*(Fintype.card F*Fintype.card F)) :
    ∃ q : AllTests (R:=R) α U, ordinaryAnchor α U q∈⨆ p : H, ⨆ (_ : ordinaryActive P v p), ordinaryFirst α U p := by
  classical
  obtain ⟨S,_,hS,J,hspan,hactive⟩ := exact_four_compatible_slots P U α v hv cover count
  let q : AllTests (R:=R) α U := ⟨(S,J),hS,hspan⟩
  refine ⟨q,?_⟩
  unfold ordinaryAnchor
  apply Submodule.sum_mem
  intro p _
  split_ifs with hp
  · have hact : ordinaryActive P v p := hactive p.1 hp.1 p.2.1 hp.2.1 hp.2.2.1
      p.2.2.1 hp.2.2.2.1 p.2.2.2 hp.2.2.2.2
    have e : (Pi.single (q,p) 1 : AllTests (R:=R) α U×H→ℂ)∈ordinaryFirst α U p :=
      Submodule.subset_span ⟨q,hp,rfl⟩
    have hle : ordinaryFirst α U p ≤ ⨆ p : H, ⨆ (_ : ordinaryActive P v p), ordinaryFirst α U p :=
      le_iSup_of_le p (le_iSup_of_le hact le_rfl)
    exact hle e
  · exact Submodule.zero_mem _

#print axioms ordinary_exact_almostcover
end
end LeanSuite.PPTSlot
