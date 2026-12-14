import Suite.PPTActivationWinningClassical
import Suite.PPTActivationEncodingAssignedTensor
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open PPTActivationFiniteGame
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {A B X Y L M : Type}
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype L] [Fintype M]
  [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y] [DecidableEq L] [DecidableEq M]

def allWinRepeated (j : ℕ) (win : X→Y→L→M→Prop) :
    (Fin j→X)→(Fin j→Y)→(Fin j→L)→(Fin j→M)→Prop :=
  fun x y a b=>∀ i,win (x i) (y i) (a i) (b i)

def independentQuestions (j : ℕ) (q : X→Y→ℝ) (x : Fin j→X) (y : Fin j→Y) : ℝ :=
  ∏ i,q (x i) (y i)

def repeatedPOVM (j : ℕ) (U : X→L→Matrix A A ℂ) (x : Fin j→X) (a : Fin j→L) :
    Matrix (Fin j→A) (Fin j→A) ℂ :=
  tensorProductMatrix (fun i=>U (x i) (a i))

theorem independent_questions_mass (j : ℕ) (q : X→Y→ℝ) (m : ∑ x,∑ y,q x y=1) :
    ∑ x,∑ y,independentQuestions j q x y=1 := by
  unfold independentQuestions
  calc
    _ = ∑ x : Fin j→X,∏ i,∑ y,q (x i) y :=
      Finset.sum_congr rfl (fun x _=>(Fintype.prod_sum _).symm)
    _ = ∏ i : Fin j,∑ x,∑ y,q x y := (Fintype.prod_sum (fun _ : Fin j => fun x : X=>∑ y,q x y)).symm
    _ = _ := by simp [m]

theorem repeated_quantum_score_exactly_one
    (win : X→Y→L→M→Prop) (q : X→Y→ℝ) (qm : ∑ x,∑ y,q x y=1)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (u : ∀ x,POVM (U x)) (v : ∀ y,POVM (V y))
    (R : Matrix (A×B) (A×B) ℂ) (rt : R.trace=1)
    (perf : ∀ x y a b,¬win x y a b→weight R (U x a) (V y b)=0) (j : ℕ) :
    (winningObservable (allWinRepeated j win) (independentQuestions j q) (repeatedPOVM j U) (repeatedPOVM j V) *
      partyTensorPower (fun _ : Fin j=>R)).trace.re=1 := by
  classical
  apply winning_observable_perfect _ _ (independent_questions_mass j q qm)
  · exact fun x=>PPTActivationEncoding.assigned_tensor_povm _ (fun i=>u (x i))
  · exact fun y=>PPTActivationEncoding.assigned_tensor_povm _ (fun i=>v (y i))
  · rw [partyTensorPower_trace]
    simp [rt]
  · intro x y a b ne
    have lose : ∃ i : Fin j,¬win (x i) (y i) (a i) (b i) := by
      simpa only [allWinRepeated,not_forall] using ne
    obtain ⟨i,fail⟩ := lose
    unfold repeatedPOVM
    rw [PPTActivationEncoding.assigned_tensor_Born_factorization]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (perf _ _ _ _ fail)

#print axioms repeated_quantum_score_exactly_one
end
end PPTActivationSchmidt
