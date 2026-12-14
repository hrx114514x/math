import Suite.PPTV23ReversibleLeavesBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace LeanSuite.PPTSlot
open scoped BigOperators
open MeasureTheory
noncomputable section

theorem integral_pow_zero_to (n : ℕ) (t : ℝ) :
    (∫ x in (0:ℝ)..t,x^n)=t^(n+1)/((n:ℝ)+1) := by
  have e : (n:ℝ)+1≠0 := by positivity
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => y^(n+1)/((n:ℝ)+1)) (x^n) x := by
    have z := ((hasDerivAt_id x).pow (n+1)).div_const ((n:ℝ)+1)
    convert z using 1
    simp [Nat.cast_add,Nat.cast_one,e,mul_comm]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    ((continuous_id.pow n).intervalIntegrable 0 t)

/-- Iterated ordered-site residence volume before including any
fixed total leaf residence time. -/
def orderedWaitVolume : ℕ→ℝ→ℝ
  | 0 => fun _ => 1
  | n+1 => fun t => ∫ u in (0:ℝ)..t, orderedWaitVolume n u

theorem orderedWaitVolume_closed (n : ℕ) (t : ℝ) : orderedWaitVolume n t=t^n/(n.factorial:ℝ) := by
  induction n generalizing t with
  | zero => simp [orderedWaitVolume]
  | succ n ih =>
    rw [orderedWaitVolume]
    simp_rw [ih,div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,integral_pow_zero_to,Nat.factorial_succ]
    have f : (n.factorial:ℝ)≠0 := by positivity
    have e : (n:ℝ)+1≠0 := by positivity
    simp [Nat.cast_add,Nat.cast_one]
    field_simp
    exact Or.inl (mul_comm _ _)

theorem excursion_interleaving_simplifies (l j : ℕ) (t : ℝ) :
    (((l+j).choose j:ℕ):ℝ)*orderedWaitVolume (l+j) t=
      t^(l+j)/((l.factorial:ℝ)*(j.factorial:ℝ)) := by
  rw [orderedWaitVolume_closed]
  have H := Nat.add_choose_mul_factorial_mul_factorial l j
  have H' : (((l+j).choose j:ℕ):ℝ)*(l.factorial:ℝ)*(j.factorial:ℝ)=((l+j).factorial:ℝ) := by exact_mod_cast H
  have f : ((l+j).factorial:ℝ)≠0 := by positivity
  have fa : (l.factorial:ℝ)≠0 := by positivity
  have fb : (j.factorial:ℝ)≠0 := by positivity
  field_simp
  linear_combination t^(l+j)*H'

#print axioms orderedWaitVolume_closed
#print axioms excursion_interleaving_simplifies
end
end LeanSuite.PPTSlot
