import Suite.PrattResumeSmoothTestNorm
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem PrattBoundedSmoothTest.uniform_derivative_bound (F : PrattBoundedSmoothTest)
    (C : ℝ) (hC : ∀ x,|F.f x|≤C) (x : ℝ) :
    |F.d x|≤2*C+1 := by
  have h := (F.affine x 1 (by norm_num)).taylor_bound 1
  change |F.f (x+1*1)/(1*1)-F.f (x+1*0)/(1*1)-
    (1*F.d (x+1*0)/(1*1))*1|≤(1:ℝ)^2 at h
  norm_num at h
  have ht := abs_sub (F.f (x+1)) (F.f x)
  have hs := (abs_sub (F.f (x+1)-F.f x) (F.f (x+1)-F.f x-F.d x)).trans
    (add_le_add (ht.trans (add_le_add (hC _) (hC _))) h)
  rwa [sub_sub_cancel,show C+C+1=2*C+1 by ring] at hs

theorem PrattBoundedSmoothTest.global_lipschitz_bound (F : PrattBoundedSmoothTest)
    (C : ℝ) (hC : ∀ x,|F.f x|≤C) (x y : ℝ) :
    |F.f x-F.f y|≤(2*C+1)*|x-y| := by
  have hB : 0≤2*C+1 := (abs_nonneg _).trans (F.uniform_derivative_bound C hC 0)
  have hA (a b : ℝ) (hab : a<b) : |F.f b-F.f a|≤(2*C+1)*(b-a) := by
    obtain ⟨z,_,hz⟩:=exists_hasDerivAt_eq_slope F.f F.d hab
      F.cont.continuousOn (fun t _=>F.deriv t)
    have h := (eq_div_iff (sub_pos.mpr hab).ne').mp hz
    rw [←h,abs_mul,abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (F.uniform_derivative_bound C hC z) (sub_nonneg.mpr hab.le)
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_sub_comm x y,abs_of_pos (sub_pos.mpr h),abs_sub_comm (F.f x) (F.f y)]
    exact hA x y h
  · simp
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact hA y x h

#print axioms PrattBoundedSmoothTest.global_lipschitz_bound
end
end Pratt
