import Suite.PPTActivationForwardBellGap
namespace PPTActivationSchmidt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {X Y L M : Type} [Fintype X] [Fintype Y] [Fintype L] [Fintype M]
  [DecidableEq X] [DecidableEq Y]

def tableLaw (p : X→L→ℝ) (f : X→L) : ℝ := ∏ x,p x (f x)

theorem tableLaw_sum (p : X→L→ℝ) (mass : ∀ x,∑ a,p x a=1) :
    ∑ f,tableLaw p f=1 := by
  rw [show (∑ f,tableLaw p f)=∏ x,∑ a,p x a from (Fintype.prod_sum p).symm]
  simp [mass]

theorem tableLaw_marginal_expectation (p : X→L→ℝ) (mass : ∀ x,∑ a,p x a=1)
    (x : X) (h : L→ℝ) :
    ∑ f,tableLaw p f*h (f x)=∑ a,p x a*h a := by
  classical
  let m (q : X) (a : L) := if q=x then h a else 1
  have e (f : X→L) : (∏ q,m q (f q))=h (f x) := by
    rw [Finset.prod_eq_single x]
    · simp [m]
    · intro q _ e; simp [m,e]
    · simp
  have g (q : X) (ne : q≠x) : ∑ a,p q a*m q a=1 := by simp [m,ne,mass]
  calc
    _ = ∑ f : X→L,∏ q,p q (f q)*m q (f q) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.prod_mul_distrib,e]
      rfl
    _ = ∏ q,∑ a,p q a*m q a := (Fintype.prod_sum (fun q : X => fun a : L=>p q a*m q a)).symm
    _ = _ := by
      rw [Finset.prod_eq_single x]
      · simp [m]
      · intro q _ ne; exact g q ne
      · simp

theorem paired_product_table_expectation (p : X→L→ℝ) (q : Y→M→ℝ)
    (mp : ∀ x,∑ a,p x a=1) (mq : ∀ y,∑ b,q y b=1)
    (x : X) (y : Y) (w : L→M→ℝ) :
    (∑ f,∑ g,tableLaw p f*tableLaw q g*w (f x) (g y)) =
      ∑ a,∑ b,p x a*q y b*w a b := by
  calc
    _ = ∑ f,tableLaw p f*(∑ b,q y b*w (f x) b) := by
      simp_rw [mul_assoc,←Finset.mul_sum,tableLaw_marginal_expectation q mq y]
    _ = ∑ a,p x a*(∑ b,q y b*w a b) :=
      tableLaw_marginal_expectation p mp x (fun a=>∑ b,q y b*w a b)
    _ = _ := by
      simp only [Finset.mul_sum,mul_assoc]

#print axioms tableLaw_marginal_expectation
#print axioms paired_product_table_expectation
end
end PPTActivationSchmidt
