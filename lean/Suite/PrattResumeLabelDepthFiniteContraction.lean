import Mathlib.Probability.Integration
import Mathlib.Tactic
namespace Pratt
open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_label_independent_mark_contraction {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Finset ι) (Z : ι→Ω→ℝ) (w : ι→ℝ)
    (hI : ∀ i∈T,Integrable (Z i) μ) (hQ : ∀ i∈T,Integrable (fun x=>(Z i x)^2) μ)
    (hM : ∀ i∈T,(∫ x,Z i x ∂μ)=0)
    (hInd : ∀ i∈T,∀ j∈T,i≠j→IndepFun (Z i) (Z j) μ) :
    (∫ x,(∑ i∈T,w i*Z i x)^2 ∂μ)=
      ∑ i∈T,(w i)^2*(∫ x,(Z i x)^2 ∂μ) := by
  have hi (i j : ι) (hi : i∈T) (hj : j∈T) :
      Integrable (fun x=>(w i*Z i x)*(w j*Z j x)) μ := by
    by_cases h : i=j
    · subst j
      simpa only [show ∀ a b : ℝ,(a*b)*(a*b)=a^2*b^2 by intros; ring] using
        (hQ i hi).const_mul ((w i)^2)
    · have I := (hInd i hi j hj h).integrable_mul (hI i hi) (hI j hj)
      simpa only [Pi.mul_apply,show ∀ a b c d : ℝ,(a*b)*(c*d)=(a*c)*(b*d) by intros; ring]
        using I.const_mul (w i*w j)
  have he (x : Ω) : (∑ i∈T,w i*Z i x)^2=
      ∑ i∈T,∑ j∈T,(w i*Z i x)*(w j*Z j x) := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  simp_rw [he]
  rw [integral_finset_sum T (fun i hi' => integrable_finset_sum T (fun j hj=>hi i j hi' hj))]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [integral_finset_sum T (fun j hj=>hi i j hi' hj)]
  rw [Finset.sum_eq_single i]
  · simp only [show ∀ a b : ℝ,(a*b)*(a*b)=a^2*b^2 by intros; ring,integral_const_mul]
  · intro j hj hij
    have eq : (fun x=>(w i*Z i x)*(w j*Z j x)) =
        (fun x=>(w i*w j)*(Z i x*Z j x)) := by funext x; ring
    rw [eq,integral_const_mul]
    have e := (hInd i hi' j hj (Ne.symm hij)).integral_mul_of_integrable (hI i hi') (hI j hj)
    change (∫ x,Z i x*Z j x ∂μ)=(∫ x,Z i x ∂μ)*(∫ x,Z j x ∂μ) at e
    rw [e,hM i hi',zero_mul,mul_zero]
  · exact fun h=>(h hi').elim

theorem pratt_label_independent_mark_cost_bound {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Finset ι) (Z : ι→Ω→ℝ) (w : ι→ℝ) (D : ℝ)
    (hI : ∀ i∈T,Integrable (Z i) μ) (hQ : ∀ i∈T,Integrable (fun x=>(Z i x)^2) μ)
    (hM : ∀ i∈T,(∫ x,Z i x ∂μ)=0)
    (hInd : ∀ i∈T,∀ j∈T,i≠j→IndepFun (Z i) (Z j) μ)
    (hD : ∀ i∈T,(∫ x,(Z i x)^2 ∂μ)≤D) :
    (∫ x,(∑ i∈T,w i*Z i x)^2 ∂μ)≤D*(∑ i∈T,(w i)^2) := by
  rw [pratt_label_independent_mark_contraction μ T Z w hI hQ hM hInd,mul_comm D,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (hD i hi) (sq_nonneg _))

#print axioms pratt_label_independent_mark_cost_bound
end
end Pratt
