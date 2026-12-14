import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem retain_first_two_binomial (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (k : ℕ) :
    x^(k+1) + ((k+1:ℕ):ℝ)*y*x^k ≤ (x+y)^(k+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have H := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
      have hD : 0≤((k+1:ℕ):ℝ)*y^2*x^k := by positivity
      have E : (x^(k+1) + ((k+1:ℕ):ℝ)*y*x^k)*(x+y) =
          x^(k+1+1) + ((k+1+1:ℕ):ℝ)*y*x^(k+1)+((k+1:ℕ):ℝ)*y^2*x^k := by
        push_cast
        simp only [pow_succ x]
        ring
      rw [E,← pow_succ] at H
      linarith only [H,hD]

def finiteESymm {α : Type*} (S : Finset α) (w : α→ℝ) (k : ℕ) : ℝ :=
  ∑ U∈S.powersetCard k, ∏ x∈U,w x

theorem finiteESymm_insert_succ {α : Type*} [DecidableEq α] (S : Finset α) (w : α→ℝ)
    (a : α) (ha : a∉S) (k : ℕ) :
    finiteESymm (insert a S) w (k+1) = finiteESymm S w (k+1)+w a*finiteESymm S w k := by
  unfold finiteESymm
  rw [Finset.powersetCard_succ_insert ha]
  have hdis : Disjoint (S.powersetCard (k+1)) ((S.powersetCard k).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro U h₁ h₂
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp h₂
    exact ha ((Finset.mem_powersetCard.mp h₁).1 (Finset.mem_insert_self _ _))
  have hin : Set.InjOn (insert a) (↑(S.powersetCard k) : Set (Finset α)) := by
    intro U hU V hV heq
    have hU' : a∉U := fun h=>ha ((Finset.mem_powersetCard.mp hU).1 h)
    have hV' : a∉V := fun h=>ha ((Finset.mem_powersetCard.mp hV).1 h)
    simpa only [Finset.erase_insert hU',Finset.erase_insert hV'] using congrArg (fun Q : Finset α=>Q.erase a) heq
  rw [Finset.sum_union hdis,Finset.sum_image (fun _ hu _ hv h=>hin hu hv h),Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro U hU
  rw [Finset.prod_insert (fun hh => ha ((Finset.mem_powersetCard.mp hU).1 hh))]

/-- Exact weighted ℓ! divisor-subset saving used in simultaneous prime
    amplification. No equal-weight assumption is made. -/
theorem finiteESymm_factorial_le_pow {α : Type*} [DecidableEq α]
    (S : Finset α) (w : α→ℝ) (hw : ∀ x∈S,0≤w x) (k : ℕ) :
    (k.factorial:ℝ)*finiteESymm S w k ≤ (∑ x∈S,w x)^k := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
      cases k with
      | zero => simp [finiteESymm]
      | succ k =>
          have hnil : (∅ : Finset α).powersetCard (k+1)=∅ :=
            Finset.powersetCard_eq_empty.mpr (by simp)
          simp [finiteESymm,hnil]
  | insert a S ha ih =>
      have hA : 0≤w a := hw a (Finset.mem_insert_self _ _)
      have hS (x : α) (hx : x∈S) : 0≤w x := hw x (Finset.mem_insert_of_mem hx)
      let T := ∑ x∈S,w x
      have hT : 0≤T := Finset.sum_nonneg hS
      cases k with
      | zero => simp [finiteESymm]
      | succ k =>
          rw [finiteESymm_insert_succ S w a ha,Finset.sum_insert ha]
          have H₁ := ih hS (k+1)
          have H₂ := ih hS k
          have H₃ := mul_le_mul_of_nonneg_left H₂ (show 0≤((k+1:ℕ):ℝ)*w a by positivity)
          have HH := retain_first_two_binomial T (w a) hT hA k
          change _ ≤ (w a+T)^(k+1)
          rw [add_comm (w a) T]
          apply le_trans _ HH
          rw [mul_add]
          have E : ((k+1).factorial:ℝ)*(w a*finiteESymm S w k) =
              ((k+1:ℕ):ℝ)*w a*((k.factorial:ℝ)*finiteESymm S w k) := by
            rw [Nat.factorial_succ,Nat.cast_mul]; ring
          rw [E]
          exact add_le_add H₁ H₃

#print axioms finiteESymm_factorial_le_pow
end
end Pratt
