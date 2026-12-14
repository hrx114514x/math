import Suite.PPTActivationActualRepresentedSeed

namespace PPTActivationRepresented
open LeanSuite.PPTSlot PPTActivationForward
open scoped Matrix BigOperators ComplexOrder
noncomputable section

/-- An interface for the referenced operational (not matrix-algebraic)
conclusion. The predicate must be supplied by the completed-public-
protocol model. Nothing in this file proves that external rule. -/
def RepresentedStateObstruction
    (Blocked : ∀ (A B : Type) [Fintype A] [Fintype B],Matrix (A×B) (A×B) ℂ→Prop) : Prop :=
    ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (L : Matrix (C×A) (C×A) ℂ) (R : Matrix (C×B) (C×B) ℂ),
      PPTChoiPositive L→PPTChoiPositive R→
      ∀ W : Matrix (A×B) (A×B) ℂ,
        W.PosSemidef→W.trace=1→
        mapFromChoi (jointLocalChoi L R) (omegaProjector (B:=C))=W→Blocked A B W

/-- Applies the explicit operational premise to every positive power
of the same actual 6×10 perfect-game state. The game itself does not
use the premise. -/
theorem actual_six_by_ten_game_and_conditional_protocol_obstruction
    (Blocked : ∀ (A B : Type) [Fintype A] [Fintype B],Matrix (A×B) (A×B) ℂ→Prop)
    (operational : RepresentedStateObstruction Blocked) :
    Nonempty (ActualPerfectTensorGame PPTActivationSeed.normalizedSeed) ∧
    ∀ n : ℕ, 0<n →
      Blocked (Fin n→PPTLinks.A) (Fin n→PPTLinks.B)
        (partyTensorPower (fun _ : Fin n=>PPTActivationSeed.normalizedSeed)) := by
  refine ⟨actual_six_by_ten_seed_has_perfect_game,?_⟩
  intro n _
  let W := partyTensorPower (fun _ : Fin n=>PPTActivationSeed.normalizedSeed)
  obtain ⟨L,R,pl,pr,eq⟩:=actual_seed_every_copy_has_local_PPT_representation n
  obtain ⟨P,T,_,_,_,_⟩:=PPTActivationSeed.normalized_seed_kernel_tests
  have wp : W.PosSemidef := partyTensorPower_pos _ (fun _=>P)
  have wt : W.trace=1 := by
    rw [show W.trace=∏ _ : Fin n,PPTActivationSeed.normalizedSeed.trace from partyTensorPower_trace _]
    simp [T]
  exact operational _ _ _ L R pl pr W wp wt eq

#print axioms actual_six_by_ten_game_and_conditional_protocol_obstruction
end
end PPTActivationRepresented
