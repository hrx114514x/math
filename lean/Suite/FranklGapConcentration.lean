import Suite.FranklPivotPrice
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

namespace FranklGapConcentration
open Finset Real FranklPivotPrice
noncomputable section

/-- The continuous harmonic weight is convex on positive reals. A direct
two-point calculation proves concavity of t/(t+1), then log concavity
proves convexity of the negative logarithm of that fraction. -/
theorem harmonic_convex : ConvexOn ℝ (Set.Ioi 0) harmonic := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  let t := a*x+b*y
  let f := fun u : ℝ => u/(u+1)
  have hxy : 0 < t := by
    by_cases h : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
    · have h' : a=0 := by linarith
      have h'' : b=1 := by linarith
      simpa [t,h',h''] using hy
  have hf {u : ℝ} (hu : 0 < u) : 0 < f u := by
    dsimp [f]
    positivity
  have hdiff :
      f t - (a*f x + b*f y) = a*b*(x-y)^2 / ((x+1)*(y+1)*(t+1)) := by
    have h1 : 0 < x+1 := by positivity
    have h2 : 0 < y+1 := by positivity
    have h3 : 0 < t+1 := by positivity
    dsimp [f]
    field_simp [h1.ne',h2.ne',h3.ne']
    dsimp [t]
    rw [show b = 1-a by linarith]
    <;> ring
  have hineq : a*f x+b*f y ≤ f t := by
    apply sub_nonneg.mp
    rw [hdiff]
    positivity
  have hj := strictConcaveOn_log_Ioi.concaveOn.2
    (show f x ∈ Set.Ioi (0:ℝ) from hf hx)
    (show f y ∈ Set.Ioi (0:ℝ) from hf hy) ha hb hab
  simp only [smul_eq_mul] at hj
  have hmean : 0 < a*f x+b*f y := by
    by_cases h : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hf hx)) (mul_nonneg hb (hf hy).le)
    · have h' : a=0 := by linarith
      have h'' : b=1 := by linarith
      simp [h',h'',hf hy]
  have hlog := hj.trans (Real.log_le_log hmean hineq)
  have hH (u : ℝ) (hu : 0 < u) : harmonic u = -log (f u) := by
    have h₁ : 0 < u+1 := by positivity
    unfold harmonic f
    rw [log_div h₁.ne' hu.ne',log_div hu.ne' h₁.ne']
    ring
  simp only [smul_eq_mul]
  change harmonic t ≤ a*harmonic x+b*harmonic y
  rw [hH t hxy,hH x hx,hH y hy]
  linarith

variable {A K : Type*} [DecidableEq A]
open scoped Classical

/-- Exact feasible gap concentration in scalar Lemma 2: the harmonic
objective over *any* allowed gap simplex is bounded by its single-gap
vertex values. Prefix sets can be arbitrary, so this includes all prefix
positions and all permitted locations after the marked rows are fixed. -/
theorem gap_endpoints_suffice (S : Finset A) (rows : Finset K) (pre : K → Finset A)
    (base : K → ℝ) (d gain : A → ℝ) (U : ℝ)
    (hpre : ∀ k ∈ rows, pre k ⊆ S) (hb : ∀ k ∈ rows, 0 < base k)
    (hd : ∀ a ∈ S, 0 ≤ d a) (hD : 0 < ∑ a ∈ S, d a)
    (hvertex : ∀ a ∈ S,
      (∑ b ∈ S, d b)*gain a +
        ∑ k ∈ rows, harmonic (base k + if a ∈ pre k then (∑ b ∈ S, d b) else 0) ≤ U) :
    (∑ a ∈ S, d a*gain a) +
      ∑ k ∈ rows, harmonic (base k + ∑ a ∈ pre k, d a) ≤ U := by
  let D := ∑ a ∈ S, d a
  let w := fun a => d a/D
  let v := fun k a => base k + if a ∈ pre k then D else 0
  have hw (a) (ha : a ∈ S) : 0 ≤ w a := div_nonneg (hd a ha) hD.le
  have hsum : ∑ a ∈ S, w a = 1 := by
    simp only [w, ← sum_div]
    exact div_self hD.ne'
  have hmul (a) : w a * D = d a := div_mul_cancel₀ _ hD.ne'
  have hmean (k) (hk : k ∈ rows) :
      (∑ a ∈ S, w a • v k a) = base k + ∑ a ∈ pre k, d a := by
    calc
      _ = ∑ a ∈ S, (w a*base k + if a ∈ pre k then d a else 0) := by
        apply sum_congr rfl
        intro a ha
        by_cases hh : a ∈ pre k <;> simp [v,hh,mul_add,hmul]
      _ = base k + ∑ a ∈ S.filter (fun a => a ∈ pre k), d a := by
        rw [sum_add_distrib, ← sum_mul, hsum, one_mul, ← sum_filter]
      _ = _ := by
        rw [show S.filter (fun a => a ∈ pre k) = pre k by
          ext a
          simp only [mem_filter]
          exact ⟨And.right, fun h => ⟨hpre k hk h,h⟩⟩]
  have hj (k) (hk : k ∈ rows) :
      harmonic (base k + ∑ a ∈ pre k, d a) ≤
        ∑ a ∈ S, w a * harmonic (v k a) := by
    have h := harmonic_convex.map_sum_le hw hsum (p := v k) (fun a ha => by
      change 0 < v k a
      have hh := hb k hk
      change 0 < base k + (if a ∈ pre k then D else 0)
      split_ifs <;> linarith)
    rw [hmean k hk] at h
    simpa only [smul_eq_mul] using h
  have hlin : (∑ a ∈ S, d a*gain a) = ∑ a ∈ S, w a*(D*gain a) := by
    apply sum_congr rfl
    intro a ha
    rw [← mul_assoc, hmul]
  calc
    _ ≤ (∑ a ∈ S, d a*gain a) + ∑ k ∈ rows, ∑ a ∈ S, w a*harmonic (v k a) :=
      add_le_add_left (sum_le_sum hj) _
    _ = ∑ a ∈ S, w a * (D*gain a + ∑ k ∈ rows, harmonic (v k a)) := by
      rw [hlin, Finset.sum_comm (s := rows) (t := S), ← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      rw [mul_add,mul_sum]
    _ ≤ ∑ a ∈ S, w a*U := by
      apply sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_left (hvertex a ha) (hw a ha)
    _ = U := by rw [← sum_mul,hsum,one_mul]

end
end FranklGapConcentration

#print axioms FranklGapConcentration.harmonic_convex
#print axioms FranklGapConcentration.gap_endpoints_suffice
