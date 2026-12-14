import Suite.FranklV22YZExteriorGram
namespace FranklV22YZS7Aggregate
open Finset
open scoped BigOperators
theorem padded_plane_implies_support
    {I : Type*} [Fintype I] (w x h g f : I → ℝ) (high : I → Prop)
    [DecidablePred high] (m a e l c d A B : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hm : ∑ i, w i * x i = m)
    (ha : ∑ i, w i * (if high i then x i else 0) = a)
    (he : ∑ i, w i * (if high i then 0 else x i*h i) ≤ e)
    (hl : 0 ≤ l)
    (hL : ∀ i, ¬ high i → x i*f i ≤ A*(x i*g i)+l*(x i*h i)+c*x i)
    (hH : ∀ i, high i → x i*f i ≤ B*(x i*g i)+d*x i)
    (hbudget : l*e+c*(m-a)+d*a ≤ 0) :
    ∑ i, w i*(x i*f i) ≤
    A*(∑ i, w i*(if high i then 0 else x i*g i)) +
    B*(∑ i, w i*(if high i then x i*g i else 0)) := by
  let lo := fun i => if high i then 0 else x i*g i
  let hi := fun i => if high i then x i*g i else 0
  let en := fun i => if high i then 0 else x i*h i
  let xa := fun i => if high i then x i else 0
  have pt (i : I) : w i*(x i*f i) ≤ w i*(A*lo i+B*hi i+l*en i+c*(x i-xa i)+d*xa i) := by
    apply mul_le_mul_of_nonneg_left _ (hw i)
    by_cases H : high i
    · simpa [lo,hi,en,xa,H] using hH i H
    · simpa [lo,hi,en,xa,H] using hL i H
  have S := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) => pt i)
  simp_rw [mul_add,mul_sub,←mul_assoc,sum_add_distrib,sum_sub_distrib] at S
  simp_rw [mul_comm (w _) A,mul_comm (w _) B,mul_comm (w _) l,
    mul_comm (w _) c,mul_comm (w _) d,mul_assoc,←mul_sum] at S
  change (∑ i, w i*(x i*f i)) ≤ A*(∑ i,w i*lo i)+B*(∑ i,w i*hi i)+
    l*(∑ i,w i*en i)+(c*(∑ i,w i*x i)-c*(∑ i,w i*xa i))+d*(∑ i,w i*xa i) at S
  change (∑ i,w i*en i) ≤ e at he
  change (∑ i,w i*xa i) = a at ha
  rw [hm,ha] at S
  linarith [mul_le_mul_of_nonneg_left he hl]
#print axioms padded_plane_implies_support
end FranklV22YZS7Aggregate
