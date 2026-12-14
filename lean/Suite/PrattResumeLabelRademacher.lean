import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

def prattBooleanSign (b : Bool) : ℝ := if b then 1 else -1

theorem pratt_sign_orthogonality {ι : Type*} [Fintype ι] (i j : ι) :
    (∑ w : ι→Bool,prattBooleanSign (w i)*prattBooleanSign (w j))=
      if i=j then (Fintype.card (ι→Bool):ℝ) else 0 := by
  classical
  by_cases h : i=j
  · subst j
    rw [if_pos rfl]
    have E (w : ι→Bool) : prattBooleanSign (w i)*prattBooleanSign (w i)=1 := by cases w i <;> norm_num [prattBooleanSign]
    simp only [E,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  · rw [if_neg h]
    let swap (w : ι→Bool) (k : ι) := if k=i then !(w k) else w k
    have hs : Function.Involutive swap := by
      intro w
      funext k
      by_cases hk : k=i <;> simp [swap,hk]
    let e : (ι→Bool) ≃ (ι→Bool) := ⟨swap,swap,hs,hs⟩
    have H (w : ι→Bool) : prattBooleanSign ((e w) i)*prattBooleanSign ((e w) j) =
        -(prattBooleanSign (w i)*prattBooleanSign (w j)) := by
      have hj : ¬j=i := Ne.symm h
      have E : prattBooleanSign (!(w i))=-prattBooleanSign (w i) := by cases w i <;> norm_num [prattBooleanSign]
      change prattBooleanSign (swap w i)*prattBooleanSign (swap w j)=_
      simp [swap,hj,E]
    have HE := e.sum_comp (fun w=>prattBooleanSign (w i)*prattBooleanSign (w j))
    simp only [H,Finset.sum_neg_distrib] at HE
    linarith only [HE]

/-- Exact finite orthogonality before invoking monotone convergence in
    the scalar-to-coordinate reduction of labels.tex. -/
theorem pratt_sign_square_average {ι : Type*} [Fintype ι] (a : ι→ℝ) :
    ∑ w : ι→Bool,(∑ i,prattBooleanSign (w i)*a i)^2 =
      (Fintype.card (ι→Bool):ℝ)*∑ i,(a i)^2 := by
  classical
  calc
    _ = ∑ w : ι→Bool,∑ i,∑ j,
        (prattBooleanSign (w i)*prattBooleanSign (w j))*(a i*a j) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i,∑ j,∑ w : ι→Bool,
        (prattBooleanSign (w i)*prattBooleanSign (w j))*(a i*a j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [←Finset.sum_mul,pratt_sign_orthogonality]
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true,pow_two,Finset.mul_sum]

theorem pratt_scalar_to_coordinate_finite {ι π : Type*} [Fintype ι] [Fintype π]
    (a : π→ι→ℝ) (K : ℝ)
    (H : ∀ w : ι→Bool, ∑ p,(∑ i,prattBooleanSign (w i)*a p i)^2≤K) :
    ∑ p,∑ i,(a p i)^2≤K := by
  classical
  have HC : 0<(Fintype.card (ι→Bool):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have HH : (Fintype.card (ι→Bool):ℝ)*(∑ p,∑ i,(a p i)^2)≤
      (Fintype.card (ι→Bool):ℝ)*K := by
    rw [Finset.mul_sum]
    simp_rw [←pratt_sign_square_average]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=(Finset.univ : Finset (ι→Bool))) (fun w _=>H w)
  exact le_of_mul_le_mul_left HH HC

#print axioms pratt_scalar_to_coordinate_finite
end
end Pratt
