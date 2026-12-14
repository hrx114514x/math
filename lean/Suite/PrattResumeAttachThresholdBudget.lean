import Suite.PrattResumeAttachBoundedK

namespace Pratt
open scoped BigOperators
noncomputable section

private theorem pratt_inv_differences (N : ℕ) :
    ∑ i∈Finset.range N,((1:ℝ)/(i+1)-1/(i+2))=1-1/(N+1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

theorem pratt_attachment_threshold_budget (J : Finset ℕ) (hJ : ∀ j∈J,1 ≤ j) :
    ∑ j∈J,1/(256*((j+1:ℕ):ℝ)^2)<(1:ℝ)/128 := by
  classical
  by_cases h : J.Nonempty
  · let N := J.max' h
    let g (i : ℕ) := i+1
    have hS : J⊆(Finset.range N).image g := by
      intro j hj
      have hmax := Finset.le_max' J j hj
      have h₁ := hJ j hj
      exact Finset.mem_image.mpr ⟨j-1,Finset.mem_range.mpr (by unfold N; omega),by unfold g; omega⟩
    have hBound (i : ℕ) :
        1/(256*((g i+1:ℕ):ℝ)^2)≤(1:ℝ)/256*(1/(i+1)-1/(i+2)) := by
      unfold g
      push_cast
      have h1 : 0<(i:ℝ)+1 := by positivity
      have h2 : 0<(i:ℝ)+2 := by positivity
      have E : (1:ℝ)/(i+1)-1/(i+2)=1/((i+1)*(i+2)) := by field_simp; ring
      rw [show ((i:ℝ)+1+1)=i+2 by ring,E]
      rw [←one_div_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have H := mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ i+2 by linarith) h2.le
      nlinarith only [H]
    calc
      _ ≤ ∑ j∈(Finset.range N).image g,1/(256*((j+1:ℕ):ℝ)^2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>by positivity)
      _ = ∑ i∈Finset.range N,1/(256*((g i+1:ℕ):ℝ)^2) := by
        rw [Finset.sum_image (fun a _ b _ E=>by unfold g at E; omega)]
      _ ≤ ∑ i∈Finset.range N,(1:ℝ)/256*(1/(i+1)-1/(i+2)) :=
        Finset.sum_le_sum (fun i _=>hBound i)
      _ = ((1:ℝ)/256)*(1-1/(N+1)) := by rw [←Finset.mul_sum,pratt_inv_differences]
      _ < _ := by
        have H : 0≤(1:ℝ)/(N+1) := by positivity
        linarith only [H]
  · norm_num [Finset.not_nonempty_iff_eq_empty.mp h]

#print axioms pratt_attachment_threshold_budget
end
end Pratt
