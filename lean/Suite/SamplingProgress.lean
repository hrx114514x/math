import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! Formalizes the exact potential contraction in
"Rational updates and termination" of the FKS sampling manuscript.
The existence of a matching obtaining the stated price gain is NOT assumed
as an axiom of this module; it is an explicit hypothesis of the update bound. -/
namespace LeanSuite.SamplingProgress
open scoped BigOperators

variable {E : Type*} [Fintype E]

noncomputable def normSq (f : E → ℝ) : ℝ := ∑ e, (f e)^2
noncomputable def deficit (y v : E → ℝ) (g : ℝ) (e : E) : ℝ := max (y e + g - v e) 0
noncomputable def mix (v a : E → ℝ) (t : ℝ) (e : E) : ℝ := (1-t)*v e+t*a e

theorem positive_part_squared_update (x u : ℝ) :
    (max (x+u) 0)^2 ≤ (max x 0+u)^2 := by
  have ht : max (x+u) 0 ≤ max (max x 0+u) 0 :=
    max_le_max_right 0 (add_le_add_right (le_max_left x 0) u)
  have hq : (max (x+u) 0)^2 ≤ (max (max x 0+u) 0)^2 :=
    pow_le_pow_left₀ (le_max_right _ _) ht _
  apply le_trans hq
  by_cases hx : 0 ≤ max x 0+u
  · rw [max_eq_left hx]
  · rw [max_eq_right (le_of_not_ge hx), zero_pow (by norm_num : (2 : Nat) ≠ 0)]
    exact sq_nonneg _

theorem mix_expansion (y v a : E → ℝ) (g t : ℝ) :
    normSq (deficit y (mix v a t) g) ≤
      normSq (deficit y v g) +
        2*t*(∑ e, deficit y v g e*(v e-a e)) + t^2*normSq (fun e => v e-a e) := by
  let d := deficit y v g
  have hdec (e : E) : deficit y (mix v a t) g e = max (y e+g-v e+t*(v e-a e)) 0 := by
    unfold deficit mix
    congr 1
    ring
  have hterm (e : E) : (deficit y (mix v a t) g e)^2 ≤ (d e+t*(v e-a e))^2 := by
    rw [hdec]
    exact positive_part_squared_update _ _
  calc
    _ ≤ ∑ e, (d e+t*(v e-a e))^2 := Finset.sum_le_sum (fun e _ => hterm e)
    _ = _ := by
      unfold normSq
      simp_rw [show ∀ z b : ℝ, (z+t*b)^2 = z^2+2*t*(z*b)+t^2*b^2 by intro z b; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl

theorem norm_sub_cap (v a : E → ℝ)
    (hv : ∀ e, 0 ≤ v e ∧ v e ≤ 1) (ha : ∀ e, 0 ≤ a e ∧ a e ≤ 1) :
    normSq (fun e => v e-a e) ≤ (Fintype.card E : ℝ) := by
  have h (e : E) : (v e-a e)^2 ≤ 1 := by
    have h₁ : 0 ≤ 1-(v e-a e) := by linarith only [(hv e).2,(ha e).1]
    have h₂ : 0 ≤ 1+(v e-a e) := by linarith only [(hv e).1,(ha e).2]
    nlinarith only [mul_nonneg h₁ h₂]
  calc
    _ ≤ ∑ _ : E, (1:ℝ) := Finset.sum_le_sum (fun e _ => h e)
    _ = _ := by simp

theorem update_decreases (y v a : E → ℝ) (g t k D n : ℝ)
    (hv : ∀ e, 0 ≤ v e ∧ v e ≤ 1) (ha : ∀ e, 0 ≤ a e ∧ a e ≤ 1)
    (ht : 0 ≤ t) (hn : (Fintype.card E : ℝ) ≤ n)
    (hprice : k*D ≤ ∑ e, deficit y v g e*(a e-v e)) :
    normSq (deficit y (mix v a t) g) ≤
      normSq (deficit y v g) - 2*t*k*D + n*t^2 := by
  have h₁ := mix_expansion y v a g t
  have heq : (∑ e, deficit y v g e*(v e-a e)) =
      -(∑ e, deficit y v g e*(a e-v e)) := by
    rw [← Finset.sum_neg_distrib]
    congr 1
    ext e
    ring
  rw [heq] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hprice (show 0 ≤ 2*t by positivity)
  have h₃ := mul_le_mul_of_nonneg_left ((norm_sub_cap v a hv ha).trans hn) (sq_nonneg t)
  nlinarith only [h₁,h₂,h₃]

theorem geometric_step {S U t k D n : ℝ}
    (hS : S ≤ n*D^2) (hstep : U ≤ S-2*t*k*D+n*t^2)
    (hn : 0 < n) (hk : 0 ≤ k) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hlo : k*D/(2*n) ≤ t) (hhi : t ≤ k*D/n) :
    U ≤ (1-k^2/(2*n^2))*S := by
  have hkn : 0 ≤ k*D := mul_nonneg hk hD
  have hhi' : t*n ≤ k*D := (le_div_iff₀ hn).mp hhi
  have hq := mul_le_mul_of_nonneg_left hhi' ht
  have hlo' := mul_le_mul_of_nonneg_right hlo hkn
  have hprod : (k*D)/(2*n)*(k*D) = (k^2/(2*n^2))*(n*D^2) := by
    field_simp
    ring
  have hfrac : 0 ≤ k^2/(2*n^2) := by positivity
  have hss := mul_le_mul_of_nonneg_left hS hfrac
  rw [hprod] at hlo'
  have hdown : U ≤ S-t*(k*D) := by nlinarith only [hstep,hq]
  linarith only [hss,hdown,hlo']

omit [Fintype E] in
theorem stopping_dominates (y v : E → ℝ) (g : ℝ)
    (h : ∀ e, deficit y v g e ≤ g/2) : ∀ e, y e+g/2 ≤ v e := by
  intro e
  have h' := (le_max_left (y e+g-v e) 0).trans (h e)
  linarith only [h']

#print axioms mix_expansion
#print axioms geometric_step
end LeanSuite.SamplingProgress
