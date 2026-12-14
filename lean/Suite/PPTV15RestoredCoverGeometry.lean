import Suite.PPTV15RestoredQuantitativePairs
import Suite.PPTV15ActualAnchorRestore
import Suite.PPTV15OrdinaryAnchorMarginal

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {R A B F : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype F]
variable [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq F] [Nonempty F]
local notation "H" => R×R×F×F

def restoredPairFirst (α : A→ℂ) (U : F→Submodule ℂ (A→ℂ))
    (q₀ : AllTests (R:=R) α U) (k : ℕ) (p : Option (Fin k×H)) :
      Submodule ℂ (Tensor (Fin k) (AllTests (R:=R) α U×H)) :=
  let a := ordinaryAnchor α U q₀
  let D := diffSpace a (ordinaryAnchor α U)
  match p with
  | none => productWordSpan (fun _ : Fin k => D)
  | some (j,h) => productWordSpan (restoredLocalSpace D a j (ordinaryFirst α U h))

def restoredPairBob (PB : F→Matrix B B ℂ) (k : ℕ) (p : Option (Fin k×H)) :
    Matrix (Fin k→R→B) (Fin k→R→B) ℂ :=
  match p with
  | none => 1
  | some (j,h) => tensorProductMatrix (restoredBobFactors j (ordinaryBobProjector PB h))

/-- The actual lifted pair list, with the terminal pair kept as one
index, satisfies the exact common-anchor cover for every arbitrary
complex Bob tensor. -/
theorem restored_pair_cover_actual (PB : F→Matrix B B ℂ) (α : A→ℂ)
    (U : F→Submodule ℂ (A→ℂ)) (q₀ : AllTests (R:=R) α U)
    (cover : ∀ y : B→ℂ, y≠0 → α∈⨆ i, ⨆ (_ : PB i*ᵥy≠0), U i)
    (count : Fintype.card R=64*(Fintype.card F*Fintype.card F)) (k : ℕ)
    (y : Tensor (Fin k) (R→B)) (hy : y≠0) :
    pureTensor (fun _ : Fin k => ordinaryAnchor α U q₀) ∈
      ⨆ p : Option (Fin k×H), ⨆ (_ : restoredPairBob PB k p*ᵥy≠0),restoredPairFirst α U q₀ k p := by
  classical
  let a := ordinaryAnchor α U q₀
  let D := diffSpace a (ordinaryAnchor α U)
  let M := ⨆ p : Option (Fin k×H), ⨆ (_ : restoredPairBob PB k p*ᵥy≠0),restoredPairFirst α U q₀ k p
  have mid := actual_common_anchor_restore PB U α q₀ cover count k y hy
  have hM : (⨆ j : Fin k, ⨆ p : H, ⨆ (_ : slotAct j (ordinaryBobProjector PB p) y≠0),
        liftedFirst D a j (ordinaryFirst α U p)) ≤ M := by
    apply iSup_le
    intro j
    apply iSup_le
    intro h
    apply iSup_le
    intro act
    have eq : restoredPairBob PB k (some (j,h))*ᵥy=slotAct j (ordinaryBobProjector PB h) y := by
      rw [slotAct_as_tensor_mulVec]
      change tensorProductMatrix (restoredBobFactors j (ordinaryBobProjector PB h))*ᵥy=
        tensorProductMatrix (Function.update (fun _ : Fin k => (1:Matrix (R→B) (R→B) ℂ)) j
          (ordinaryBobProjector PB h))*ᵥy
      apply congrArg (fun z : Fin k→Matrix (R→B) (R→B) ℂ => tensorProductMatrix z*ᵥy)
      funext i
      by_cases hi : i=j
      · subst i; simp [restoredBobFactors]
      · simp [restoredBobFactors,Function.update_of_ne hi,hi]
    exact (liftedFirst_le_restored_wordSpan D a j _).trans (le_iSup_of_le (some (j,h))
      (le_iSup_of_le (by rwa [eq]) le_rfl))
  have hT : terminalFirst k D≤M := by
    rw [terminalFirst_productWordSpan]
    exact le_iSup_of_le none (le_iSup_of_le (by simpa [restoredPairBob] using hy) le_rfl)
  exact (sup_le hM hT) mid

#print axioms restored_pair_cover_actual
end
end LeanSuite.PPTSlot
