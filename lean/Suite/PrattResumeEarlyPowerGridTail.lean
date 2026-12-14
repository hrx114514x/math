import Suite.PrattResumeEarlyBoundedProgressionRow

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2600000

theorem pratt_early_power_step_bound (σ : ℝ) (j : ℕ) (hj : 0<j) (hσ : 0<σ) :
    (((j+1:ℕ):ℝ)^(-σ-1))≤
      (((j:ℝ)^(-σ))-(((j+1:ℕ):ℝ)^(-σ)))/σ := by
  let a : ℝ := j
  let b : ℝ := (j+1:ℕ)
  let F (x : ℝ) := -(x^(-σ))/σ
  have ha : 0<a := by unfold a; exact_mod_cast hj
  have hab : a≤b := by unfold a b; exact_mod_cast Nat.le_succ j
  let D := Set.Icc a b
  have hD (t : ℝ) (ht : t∈D) : HasDerivAt F (t^(-σ-1)) t := by
    have ht0 : 0<t := ha.trans_le ht.1
    have HH := ((Real.hasDerivAt_rpow_const (p:= -σ) (Or.inl ht0.ne')).neg.div_const σ)
    unfold F
    convert HH using 1
    field_simp [hσ.ne']
  have hc : ContinuousOn F D := fun t ht=>(hD t ht).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ F (interior D) :=
    fun t ht=>(hD t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have H := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc hd (C:=b^(-σ-1))
    (fun t ht=>by
      have ht' : t∈D := interior_subset ht
      rw [(hD t ht').deriv]
      exact Real.rpow_le_rpow_of_nonpos (ha.trans_le ht'.1) ht'.2 (by linarith))
    a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab
  have H1 : b-a=1 := by unfold a b; push_cast; ring
  rw [H1,mul_one] at H
  unfold F at H
  change b^(-σ-1)≤_
  convert H using 1
  unfold a b
  ring

/-- Uniform p-series tail bound for arbitrary finite bands. The cutoff
is at the left endpoint a and the band term is the right endpoint. -/
theorem pratt_early_power_grid_tail (σ : ℝ) (hσ : 0<σ) (S : Finset ℕ) (a : ℕ)
    (ha : 0<a) (hS : ∀ j∈S,a≤j) :
    (∑ j∈S,((j+1:ℕ):ℝ)^(-σ-1))≤(a:ℝ)^(-σ)/σ := by
  let n := S.sup id+1
  let T := (Finset.range n).image (fun j=>a+j)
  have hInj : Function.Injective (fun j : ℕ=>a+j) := fun _ _ h=>Nat.add_left_cancel h
  have hSub : S⊆T := by
    intro j hj
    have H := hS j hj
    have J : j≤S.sup id := Finset.le_sup (f:=id) hj
    exact Finset.mem_image.mpr ⟨j-a,Finset.mem_range.mpr (by unfold n; omega),by omega⟩
  calc
    _ ≤ ∑ j∈T,((j+1:ℕ):ℝ)^(-σ-1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _=>Real.rpow_nonneg (by positivity) _)
    _ = ∑ j∈Finset.range n,((a+j+1:ℕ):ℝ)^(-σ-1) :=
      Finset.sum_image (fun _ _ _ _ h=>hInj h)
    _ ≤ ∑ j∈Finset.range n, ((((a+j:ℕ):ℝ)^(-σ))-(((a+j+1:ℕ):ℝ)^(-σ)))/σ :=
      Finset.sum_le_sum fun j _=>pratt_early_power_step_bound σ (a+j) (by omega) hσ
    _ = (((a:ℝ)^(-σ))-(((a+n:ℕ):ℝ)^(-σ)))/σ := by
      rw [← Finset.sum_div]
      congr 1
      have H := pratt_early_sum_step_telescope (fun k=> -((k:ℝ)^(-σ))) a n
      simp_rw [neg_sub_neg] at H
      exact H
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) hσ.le

#print axioms pratt_early_power_grid_tail
end
end Pratt
