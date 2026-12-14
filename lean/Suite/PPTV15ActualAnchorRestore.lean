import Suite.PPTV15OrdinaryBobAction
import Suite.PPTV15Restore

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R A B F : Type} [Fintype R] [Fintype B] [Fintype F]
variable [DecidableEq R] [DecidableEq B] [DecidableEq F] [Nonempty F]
variable [AddCommGroup A] [Module ℂ A]
local notation "H" => R×R×F×F

def ordinaryBobProjector (P : F→Matrix B B ℂ) (p : H) : Matrix (R→B) (R→B) ℂ :=
  if p.1=p.2.1 then 0 else tensorProductMatrix (ordinaryBobShape P p)

theorem ordinaryFirst_invalid_pair (α : A) (U : F→Submodule ℂ A) (p : H)
    (h : p.1=p.2.1) : ordinaryFirst α U p=⊥ := by
  classical
  unfold ordinaryFirst
  have e : {w : (AllTests (R:=R) α U×H)→ℂ | ∃ q : AllTests (R:=R) α U, validOrdinaryLabel α U q p ∧ w=Pi.single (q,p) (1:ℂ)}=∅ := by
    ext w
    simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
    rintro ⟨q,hp,_⟩
    exact hp.2.2.1 h
  rw [e,Submodule.span_empty]

theorem ordinary_actual_projector_cover (P : F→Matrix B B ℂ) (U : F→Submodule ℂ A)
    (α : A) (v : Tensor R B) (hv : v≠0)
    (cover : ∀ y : B→ℂ, y≠0 → α∈⨆ i, ⨆ (_ : P i*ᵥy≠0), U i)
    (count : Fintype.card R=64*(Fintype.card F*Fintype.card F)) :
    ∃ q : AllTests (R:=R) α U, ordinaryAnchor α U q∈⨆ p : H, ⨆ (_ : ordinaryBobProjector P p*ᵥv≠0), ordinaryFirst α U p := by
  obtain ⟨q,hq⟩ := ordinary_exact_almostcover P U α v hv cover count
  refine ⟨q,?_⟩
  have h : (⨆ p : H, ⨆ (_ : ordinaryActive P v p), ordinaryFirst α U p) ≤
      ⨆ p : H, ⨆ (_ : ordinaryBobProjector P p*ᵥv≠0), ordinaryFirst α U p := by
    apply iSup_le
    intro p
    apply iSup_le
    intro hp
    by_cases e : p.1=p.2.1
    · rw [ordinaryFirst_invalid_pair α U p e]
      exact bot_le
    · have en : ordinaryBobProjector P p*ᵥv≠0 := by
        rw [ordinaryBobProjector,if_neg e,ordinaryBob_projector_action P p e]
        exact hp
      exact le_iSup_of_le p (le_iSup_of_le en le_rfl)
  exact h hq

/-- The source's exact restored common anchor, instantiated on the
actual original universal tests and their genuine Bob tensor
projectors, not an assumed almost-cover condition. -/
theorem actual_common_anchor_restore (P : F→Matrix B B ℂ) (U : F→Submodule ℂ A)
    (α : A) (q0 : AllTests (R:=R) α U)
    (cover : ∀ y : B→ℂ, y≠0 → α∈⨆ i, ⨆ (_ : P i*ᵥy≠0), U i)
    (count : Fintype.card R=64*(Fintype.card F*Fintype.card F)) (k : ℕ)
    (y : Tensor (Fin k) (R→B)) (hy : y≠0) :
    let a := ordinaryAnchor α U q0
    let D0 := diffSpace a (ordinaryAnchor α U)
    pureTensor (fun _ : Fin k => a) ∈
      (⨆ j : Fin k, ⨆ p : H, ⨆ (_ : slotAct j (ordinaryBobProjector P p) y≠0),
        liftedFirst D0 a j (ordinaryFirst α U p)) ⊔ terminalFirst k D0 := by
  classical
  exact restore_common_anchor_exact k (ordinaryAnchor α U q0) (ordinaryAnchor α U)
    (ordinaryFirst α U) (ordinaryBobProjector P)
    (fun v hv => ordinary_actual_projector_cover P U α v hv cover count) y hy

#print axioms actual_common_anchor_restore
end
end LeanSuite.PPTSlot
