import Suite.PrattResumePlaneWeightBound

namespace Pratt
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α]

def prattTransitionKernel (M : Finset ℕ) (good : α → Prop) [DecidablePred good]
    (next : ℕ → α → α) (w : ℕ → ℝ) (q p : α) : ℝ :=
  ∑ m ∈ M.filter (fun m=>good (next m q) ∧ next m q=p),w m

def prattFiniteStateMass (M : Finset ℕ) (good : α → Prop) [DecidablePred good]
    (next : ℕ → α → α) (w : ℕ → ℝ) : ℕ → α → ℝ
  | 0,_ => 1
  | n+1,q => ∑ m∈M.filter (fun m=>good (next m q)),w m*prattFiniteStateMass M good next w n (next m q)

theorem pratt_transition_sum (S : Finset α) (M : Finset ℕ)
    (good : α → Prop) [DecidablePred good] (next : ℕ → α → α) (w : ℕ → ℝ)
    (hS : ∀ q m, m∈M → good (next m q) → next m q∈S)
    (q : α) (V : α → ℝ) :
    ∑ p ∈ S,prattTransitionKernel M good next w q p*V p =
    ∑ m ∈ M.filter (fun m=>good (next m q)),w m*V (next m q) := by
  classical
  unfold prattTransitionKernel
  simp_rw [Finset.sum_filter,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hg : good (next m q)
  · simp only [hg,true_and,if_true]
    have H : ∑ p ∈ S, (if next m q=p then w m*V p else 0) =
        w m*V (next m q) := by
      rw [Finset.sum_ite_eq S (next m q) (fun p=>w m*V p),if_pos (hS q m hm hg)]
    exact H
  · simp [hg]

/-- The abstract run kernel is exactly the admitted multiplier sum after
    summing over endpoint states, including collisions in a residue class. -/
theorem pratt_finite_state_paths_exact (S : Finset α) (M : Finset ℕ)
    (good : α → Prop) [DecidablePred good] (next : ℕ → α → α) (w : ℕ → ℝ)
    (hS : ∀ q m, m∈M → good (next m q) → next m q∈S)
    (n : ℕ) (q : α) (hq : q∈S) :
    ∑ p∈S,prattSingleEdgePath S (prattTransitionKernel M good next w) n q p =
      prattFiniteStateMass M good next w n q := by
  classical
  induction n generalizing q with
  | zero =>
    simp only [prattSingleEdgePath,prattFiniteStateMass]
    rw [Finset.sum_ite_eq S q (fun _=> (1:ℝ)),if_pos hq]
  | succ n ih =>
    simp only [prattSingleEdgePath,prattFiniteStateMass]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    apply Eq.trans (pratt_transition_sum S M good next w hS q _)
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨hm,hg⟩:=Finset.mem_filter.mp hm
    rw [ih _ (hS q m hm hg)]

#print axioms pratt_finite_state_paths_exact
end
end Pratt
