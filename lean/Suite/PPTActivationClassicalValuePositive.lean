import Suite.PPTActivationNoiseRazEndpoint
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open PPTActivationFiniteGame
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {A B X Y L M : Type}
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype L] [Fintype M]
  [DecidableEq A] [DecidableEq B]

theorem perfect_matrix_score_forces_positive_classical_game_value
    (win : X→Y→L→M→Prop) (q : X→Y→ℝ) (q0 : ∀ x y,0≤q x y)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ) (R : Matrix (A×B) (A×B) ℂ)
    (perf : (winningObservable win q U V*R).trace.re=1) :
    0<deterministicClassicalValue win q := by
  classical
  have pos (x : X) (y : Y) (a : L) (b : M) : 0≤q x y*winningCoefficient win x y a b :=
    mul_nonneg (q0 x y) (winning_coefficient_nonneg _ _ _ _ _)
  have existsPos : ∃ (f : X→L) (g : Y→M),0<deterministicGameScore win q f g := by
    by_contra not
    have capped (f : X→L) (g : Y→M) : deterministicGameScore win q f g≤0 :=
      le_of_not_gt (fun e=>not ⟨f,g,e⟩)
    have vanished (x : X) (y : Y) (a : L) (b : M) : q x y*winningCoefficient win x y a b=0 := by
      have one : q x y*winningCoefficient win x y a b≤
          ∑ y',q x y'*winningCoefficient win x y' a b :=
        Finset.single_le_sum (fun y' _=>pos x y' a b) (Finset.mem_univ y)
      have two : (∑ y',q x y'*winningCoefficient win x y' a b) ≤
          deterministicGameScore win q (fun _=>a) (fun _=>b) :=
        Finset.single_le_sum (f:=fun x'=>∑ y',q x' y'*winningCoefficient win x' y' a b)
          (fun x' _=>Finset.sum_nonneg (fun y' _=>pos x' y' a b)) (Finset.mem_univ x)
      exact le_antisymm ((one.trans two).trans (capped _ _)) (pos _ _ _ _)
    have noW : winningObservable win q U V=0 := by simp [winningObservable,vanished]
    rw [noW,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re] at perf
    exact zero_ne_one perf
  obtain ⟨f,g,h⟩:=existsPos
  exact h.trans_le (le_csSup (Set.finite_range _).bddAbove ⟨(f,g),rfl⟩)

#print axioms perfect_matrix_score_forces_positive_classical_game_value
end
end PPTActivationSchmidt
