import Suite.PPTActivationForwardPerfectGame
namespace PPTActivationForward
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {R : Matrix (A×B) (A×B) ℂ}

def ActualPerfectTensorGame.uniformQuestionMass (G : ActualPerfectTensorGame R) : ℝ :=
  ((Fintype.card G.QA:ℝ)*(Fintype.card G.QB:ℝ))⁻¹

def ActualPerfectTensorGame.deterministicError (G : ActualPerfectTensorGame R)
    (f : G.QA→G.AA) (g : G.QB→G.AB) : ℝ := by
  classical
  exact ∑ x,∑ y,if G.losing x y (f x) (g y) then G.uniformQuestionMass else 0

theorem actual_uniform_game_error_positive (G : ActualPerfectTensorGame R) :
    0<G.uniformQuestionMass := by
  unfold ActualPerfectTensorGame.uniformQuestionMass
  exact inv_pos.mpr (mul_pos (by exact_mod_cast Fintype.card_pos (α:=G.QA))
    (by exact_mod_cast Fintype.card_pos (α:=G.QB)))

theorem actual_uniform_deterministic_error_bound (G : ActualPerfectTensorGame R)
    (f : G.QA→G.AA) (g : G.QB→G.AB) :
    G.uniformQuestionMass≤G.deterministicError f g := by
  classical
  obtain ⟨x,y,lose⟩ := G.classical_fails f g
  have h (x : G.QA) (y : G.QB) :
      0≤(if G.losing x y (f x) (g y) then G.uniformQuestionMass else 0) := by
    split_ifs
    · exact (actual_uniform_game_error_positive G).le
    · exact le_rfl
  unfold ActualPerfectTensorGame.deterministicError
  have a := Finset.single_le_sum (fun y' _=>h x y') (Finset.mem_univ y)
  have b : (∑ y', if G.losing x y' (f x) (g y') then G.uniformQuestionMass else 0) ≤
      ∑ x',∑ y', if G.losing x' y' (f x') (g y') then G.uniformQuestionMass else 0 :=
    Finset.single_le_sum (fun x' _=>Finset.sum_nonneg (fun y' _=>h x' y')) (Finset.mem_univ x)
  exact (by simpa only [if_pos lose] using a.trans b)

theorem actual_uniform_shared_randomness_error_bound (G : ActualPerfectTensorGame R)
    {J : Type} [Fintype J] (p : J→ℝ) (hp : ∀ i,0≤p i) (mass : ∑ i,p i=1)
    (f : J→G.QA→G.AA) (g : J→G.QB→G.AB) :
    G.uniformQuestionMass≤∑ i,p i*G.deterministicError (f i) (g i) := by
  calc
    _ = ∑ i,p i*G.uniformQuestionMass := by rw [←Finset.sum_mul,mass,one_mul]
    _≤_ := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left
      (actual_uniform_deterministic_error_bound G (f i) (g i)) (hp i))

#print axioms actual_uniform_shared_randomness_error_bound
end
end PPTActivationForward
