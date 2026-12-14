import Suite.PrattResumeAttachHarmonic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

private theorem rankin_telescoping_ray (s : ℝ) (a : ℕ) (hs : 0<s) :
    s*((a:ℝ)+2)^(-(1+s))≤((a:ℝ)+1)^(-s)-((a:ℝ)+2)^(-s) := by
  let x : ℝ := (a:ℝ)+1
  let y : ℝ := (a:ℝ)+2
  have hx : 0<x := by unfold x; positivity
  have hy : 0<y := by unfold y; positivity
  have H : 1/y≤Real.log y-Real.log x := by
    have HH := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at HH
    have H : x/y-1=-(1/y) := by
      unfold x y
      field_simp <;> ring
    linarith only [HH,H]
  have HE : 1+s/y≤(y/x)^s := by
    rw [Real.rpow_def_of_pos (div_pos hy hx),Real.log_div hy.ne' hx.ne']
    have H' := Real.add_one_le_exp ((Real.log y-Real.log x)*s)
    have HF := mul_le_mul_of_nonneg_right H hs.le
    have HH := (add_le_add_right HF 1).trans H'
    convert HH using 1 <;> ring
  have HH := mul_le_mul_of_nonneg_left HE (Real.rpow_nonneg hy.le (-s))
  have H₁ : y^(-s)*(y/x)^s=x^(-s) := by
    rw [Real.div_rpow hy.le hx.le,Real.rpow_neg hy.le,Real.rpow_neg hx.le]
    have Hs : y^s≠0 := (Real.rpow_pos_of_pos hy _).ne'
    field_simp [Hs]
  rw [H₁] at HH
  have H₂ : s*y^(-(1+s))=y^(-s)*(s/y) := by
    rw [show -(1+s)=-s-1 by ring,Real.rpow_sub hy,Real.rpow_one]
    ring
  change s*y^(-(1+s))≤x^(-s)-y^(-s)
  rw [H₂]
  nlinarith only [HH]

private theorem rankin_telescoping_sum (s : ℝ) (N : ℕ) :
    (∑ a∈Finset.range N,(((a:ℝ)+1)^(-s)-((a:ℝ)+2)^(-s))) =
      1-((N:ℝ)+1)^(-s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    rw [show (N:ℝ)+1+1=(N:ℝ)+2 by ring]
    ring

/-- Exact harmonic Rankin upper bound used in pressure/critical.tex and
    pressure/sparse.tex, for any finite multiplier alphabet. -/
theorem pratt_rankin_harmonic_finite (s : ℝ) (hs : 0<s) (S : Finset ℕ)
    (hS : ∀ m∈S,2≤m) :
    ∑ m∈S,(m:ℝ)^(-(1+s))≤1/s := by
  classical
  by_cases h : S.Nonempty
  · let N := S.max' h
    let g (i : ℕ) := i+2
    have hSub : S⊆(Finset.range N).image g := by
      intro m hm
      have hm₀ := hS m hm
      have hm₁ := Finset.le_max' S m hm
      exact Finset.mem_image.mpr ⟨m-2,Finset.mem_range.mpr (by unfold N; omega),by unfold g; omega⟩
    apply (le_div_iff₀ hs).mpr
    calc
      _ ≤ (∑ a∈(Finset.range N).image g,(a:ℝ)^(-(1+s)))*s :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun a _ _=>by positivity)) hs.le
      _ = ∑ a∈Finset.range N,s*((a:ℝ)+2)^(-(1+s)) := by
        rw [Finset.sum_image (fun a _ b _ e=>by unfold g at e; omega),Finset.sum_mul]
        exact Finset.sum_congr rfl (fun a _=>by unfold g; push_cast; ring)
      _ ≤ ∑ a∈Finset.range N,(((a:ℝ)+1)^(-s)-((a:ℝ)+2)^(-s)) :=
        Finset.sum_le_sum (fun a _=>rankin_telescoping_ray s a hs)
      _ = 1-((N:ℝ)+1)^(-s) := rankin_telescoping_sum s N
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
    positivity

#print axioms pratt_rankin_harmonic_finite
end
end Pratt
