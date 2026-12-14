import Suite.PPTActivationEuclidean
import Suite.PPTActivationSteering
import Suite.PPTActivationGame
import Mathlib.Data.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators Kronecker
namespace PPTActivationFiniteGame
noncomputable section

open PPTActivationEffects PPTActivationSteering PPTActivationGame
variable {A B X O : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype O]
  [DecidableEq A] [DecidableEq B]

def POVM {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
    (M : I → Matrix D D ℂ) : Prop :=
  (∀ i, (M i).PosSemidef) ∧ (∑ i, M i) = 1

/-- Matrix-trace Born rule, in the input-first particle order. -/
def weight (R : Matrix (A × B) (A × B) ℂ) (U : Matrix A A ℂ) (V : Matrix B B ℂ) : ℂ :=
  Matrix.trace ((U ⊗ₖ V) * R)

theorem weight_eq_conditional (R : Matrix (A × B) (A × B) ℂ)
    (U : Matrix A A ℂ) (V : Matrix B B ℂ) :
    weight R U V = Matrix.trace (V * conditional R U) := by
  simp only [weight, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.kroneckerMap, Matrix.of_apply, Fintype.sum_prod_type, conditional]
  simp only [Finset.mul_sum]
  conv_lhs =>
    enter [2,a,2,j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The actual first-stage POVMs are available for every supplied finite
family of admissible leaves. Orthonormal kernel geometry and the probability
laws, not the POVMs or steering conclusion, are inputs. -/
theorem first_stage_steering (R : Matrix (A × B) (A × B) ℂ) (hR : R.PosSemidef)
    (Q : X → O → Matrix A A ℂ) (hQ : ∀ x i, OrthogonalProjection (Q x i))
    (p : X → O → ℝ) (hp : ∀ x i, 0 ≤ p x i) (hps : ∀ x, (∑ i, p x i) = 1)
    (hsmall : ∀ x, ‖∑ i, (p x i:ℂ) • Q x i‖ < 1/6)
    (htest : ∀ y : B → ℂ, y ≠ 0 → ∃ (x : X) (v : O → B → ℂ), ∀ i,
      dotProduct (star (v i)) y ≠ 0 ∧ ∀ z, (Q x i).mulVec z = 0 →
        R.mulVec (PPTProductKernel.tensor z (v i)) = 0) :
    ∃ U : X → O → Matrix A A ℂ, (∀ x, POVM (U x)) ∧
      ∀ f : X → O, ∀ y : B → ℂ,
        (∀ x, y ∈ Set.range (conditional R (U x (f x))).mulVec) → y = 0 := by
  have he (x : X) : ∃ E, IsExclusion (Q x) E :=
    PPTActivationEuclidean.matrix_explicit_exclusion (p x) (hp x) (hps x) (Q x) (hQ x) (hsmall x)
  choose U hU using he
  refine ⟨U, fun x => ⟨(hU x).1,(hU x).2.1⟩, fun f y hr => ?_⟩
  by_contra hn
  obtain ⟨x,v,hx⟩ := htest y hn
  have hz := hx (f x)
  exact conditional_excludes R hR.1 (Q x (f x)) (U x (f x)) (hQ x (f x)).1
    ((hU x).1 (f x)).1 ((hU x).2.2 (f x)) (v (f x)) y hz.2 hz.1 (hr x)

/-- A complete finite-game correctness implication on actual matrix POVMs:
a small weighted support average for every table yields quantum perfect play,
whereas every deterministic classical strategy loses at an actual input pair.
The small-average premise is the preceding amplification step, not a
statement about winning strategies. -/
theorem second_stage_perfect_game
    (R : Matrix (A × B) (A × B) ℂ) (hR : R.PosSemidef) (htrace : Matrix.trace R = 1)
    (U : X → O → Matrix A A ℂ) (hU : ∀ x, POVM (U x))
    (P : X → O → Matrix B B ℂ)
    (hP : ∀ x a, OrthogonalProjection (P x a))
    (hSupport : ∀ x a, P x a * conditional R (U x a) = conditional R (U x a))
    (p : (X → O) → X → ℝ)
    (hp : ∀ f x, 0 ≤ p f x) (hps : ∀ f, (∑ x, p f x) = 1)
    (hsmall : ∀ f, ‖∑ x, (p f x:ℂ) • P x (f x)‖ < 1/6) :
    ∃ V : (X → O) → X → Matrix B B ℂ, (∀ f, POVM (V f)) ∧
      (∀ x f a v, Loses x f a v → weight R (U x a) (V f v) = 0) ∧
      (∀ alice : X → O, ∀ bob : (X → O) → X, ∃ x f, Loses x f (alice x) (bob f)) := by
  have he (f : X → O) : ∃ E, IsExclusion (fun x => P x (f x)) E :=
    PPTActivationEuclidean.matrix_explicit_exclusion (p f) (hp f) (hps f)
      (fun x => P x (f x)) (fun x => hP x (f x)) (hsmall f)
  choose V hV using he
  refine ⟨V,fun f => ⟨(hV f).1,(hV f).2.1⟩, ?_, deterministic_loses⟩
  rintro x f a v ⟨ha,hv⟩
  subst a
  subst v
  have hn : V f x * conditional R (U x (f x)) = 0 := by
    calc
      _ = V f x * (P x (f x) * conditional R (U x (f x))) := by rw [hSupport]
      _ = 0 := by rw [← mul_assoc, (hV f).2.2 x, zero_mul]
  rw [weight_eq_conditional, hn, Matrix.trace_zero]

#print axioms first_stage_steering
#print axioms second_stage_perfect_game
end
end PPTActivationFiniteGame
