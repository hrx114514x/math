import Suite.PPTActivationSchmidtRazEndpoint
import Suite.PPTActivationForwardSeedGame
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open PPTActivationForward PPTActivationFiniteGame PPTActivationRepresented
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 4100000

noncomputable def certifiedSixTenGame : ActualPerfectTensorGame PPTActivationSeed.normalizedSeed :=
  Classical.choice actual_six_by_ten_seed_has_perfect_game

abbrev GameA := Fin certifiedSixTenGame.copies→PPTLinks.A
abbrev GameB := Fin certifiedSixTenGame.copies→PPTLinks.B
abbrev GameD := Fin certifiedSixTenGame.copies→PPTLinks.B

def certifiedSeedGameWins : certifiedSixTenGame.QA→certifiedSixTenGame.QB→
    certifiedSixTenGame.AA→certifiedSixTenGame.AB→Prop :=
  fun x y a b=>¬certifiedSixTenGame.losing x y a b

def certifiedSeedGameQuestionMass (_ : certifiedSixTenGame.QA) (_ : certifiedSixTenGame.QB) : ℝ :=
  certifiedSixTenGame.uniformQuestionMass

def certifiedSeedGameState : Matrix (GameA×GameB) (GameA×GameB) ℂ :=
  partyTensorPower (fun _ : Fin certifiedSixTenGame.copies=>PPTActivationSeed.normalizedSeed)

theorem certified_seed_game_question_positive (x : certifiedSixTenGame.QA) (y : certifiedSixTenGame.QB) :
    0<certifiedSeedGameQuestionMass x y :=
  actual_uniform_game_error_positive certifiedSixTenGame

theorem certified_seed_game_uniform_mass :
    ∑ x,∑ y,certifiedSeedGameQuestionMass x y=1 := by
  unfold certifiedSeedGameQuestionMass ActualPerfectTensorGame.uniformQuestionMass
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←mul_assoc]
  exact mul_inv_cancel₀ (by positivity)

theorem certified_seed_game_trace : certifiedSeedGameState.trace=1 := by
  simp [certifiedSeedGameState,partyTensorPower_trace,PPTActivationSeed.normalized_seed_kernel_tests.2.1]

theorem certified_seed_game_zero_losing (x : certifiedSixTenGame.QA) (y : certifiedSixTenGame.QB)
    (a : certifiedSixTenGame.AA) (b : certifiedSixTenGame.AB) :
    ¬certifiedSeedGameWins x y a b→
      weight certifiedSeedGameState (certifiedSixTenGame.U x a) (certifiedSixTenGame.V y b)=0 := by
  intro h
  have lose : certifiedSixTenGame.losing x y a b := by
    classical
    have hp := h
    change ¬¬certifiedSixTenGame.losing x y a b at hp
    exact not_not.mp hp
  exact certifiedSixTenGame.perfect x y a b lose

theorem certified_seed_game_true_classical_gap
    (f : certifiedSixTenGame.QA→certifiedSixTenGame.AA) (g : certifiedSixTenGame.QB→certifiedSixTenGame.AB) :
    deterministicGameScore certifiedSeedGameWins certifiedSeedGameQuestionMass f g<1 := by
  classical
  have cap (f : certifiedSixTenGame.QA→certifiedSixTenGame.AA) (g : certifiedSixTenGame.QB→certifiedSixTenGame.AB) :
      deterministicGameScore certifiedSeedGameWins certifiedSeedGameQuestionMass f g≤
        1-certifiedSixTenGame.uniformQuestionMass := by
    have e : deterministicGameScore certifiedSeedGameWins certifiedSeedGameQuestionMass f g+
        certifiedSixTenGame.deterministicError f g=1 := by
      rw [←certified_seed_game_uniform_mass]
      unfold deterministicGameScore ActualPerfectTensorGame.deterministicError
      simp only [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : certifiedSixTenGame.losing x y (f x) (g y) <;>
        simp [winningCoefficient, certifiedSeedGameWins,certifiedSeedGameQuestionMass,h]
    linarith [actual_uniform_deterministic_error_bound certifiedSixTenGame f g]
  exact (cap f g).trans_lt
    (by linarith [actual_uniform_game_error_positive certifiedSixTenGame])

theorem certified_seed_game_actual_two_link :
    ∃ F : Matrix (GameA×GameD) (GameA×GameD) ℂ,
    ∃ G : Matrix (GameD×GameB) (GameD×GameB) ℂ,
    PPTChoiPositive F ∧ PPTChoiPositive G ∧ certifiedSeedGameState=entryContract F G := by
  obtain ⟨F,G,f,g,e⟩:=actual_seed_scaled_two_PPT_links
  refine ⟨partyTensorPower (fun _ : Fin certifiedSixTenGame.copies=>F),
    partyTensorPower (fun _ : Fin certifiedSixTenGame.copies=>G),?_,?_,?_⟩
  · refine ⟨partyTensorPower_pos _ (fun _=>f.1),?_⟩
    rw [ptWord_partyTensorPower]
    exact partyTensorPower_pos _ (fun _=>f.2)
  · refine ⟨partyTensorPower_pos _ (fun _=>g.1),?_⟩
    rw [ptWord_partyTensorPower]
    exact partyTensorPower_pos _ (fun _=>g.2)
  · rw [←tensor_entryContract,←e]
    rfl

theorem original_seed_Dk_in_arbitrarily_large_equal_dimensions
    (raz : repeatedDeterministicDecay certifiedSeedGameWins certifiedSeedGameQuestionMass) :
    ∃ η : ℝ,0<η ∧ ∀ bound : ℕ,
      ∃ d≥bound,∃ (E F : Type) (_ : Fintype E) (_ : Fintype F) (_ : DecidableEq E) (_ : DecidableEq F)
        (_ : Nonempty E) (_ : Nonempty F),
      ∃ Z : Matrix (E×F) (E×F) ℂ, Fintype.card E=d ∧ Fintype.card F=d ∧ Z.trace=1 ∧
        ActivationComplexPPTChain 2 E F Z ∧ ¬SchmidtPartiallyTransposedCone ⌊(d:ℝ)^η⌋₊ Z := by
  classical
  obtain ⟨F,G,f,g,e⟩:=certified_seed_game_actual_two_link
  have ch : ActivationComplexPPTChain 2 GameA GameB certifiedSeedGameState := by
    rw [e]
    exact .cons f (.one g)
  let D := max (Fintype.card GameA) (Fintype.card GameB)
  have d1 : 1<D := by
    have bb : 1<Fintype.card GameB := by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
      exact Nat.one_lt_pow certifiedSixTenGame.copies_pos.ne' (by decide)
    exact bb.trans_le (le_max_right _ _)
  exact large_equal_dimensions_outside_Dk_given_Raz 2 certifiedSeedGameState certified_seed_game_trace ch
    certifiedSeedGameWins certifiedSeedGameQuestionMass certified_seed_game_uniform_mass
    (fun x y=>(certified_seed_game_question_positive x y).le) certifiedSixTenGame.U certifiedSixTenGame.V
    certifiedSixTenGame.povmA certifiedSixTenGame.povmB certified_seed_game_zero_losing D d1
    (le_max_left _ _) (le_max_right _ _) raz

#print axioms certified_seed_game_true_classical_gap
#print axioms original_seed_Dk_in_arbitrarily_large_equal_dimensions
end
end PPTActivationSchmidt
