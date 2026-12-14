import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1500000

def prattLabelMarkedLogWeight (n : ℕ) : ℝ :=
  Real.log (max (n:ℝ) 2)/(max (n:ℝ) 2-1)

theorem pratt_label_marked_log_weight_exact (n : ℕ) (hn : 2≤n) :
    prattLabelMarkedLogWeight n=Real.log (n:ℝ)/((n:ℝ)-1) := by
  unfold prattLabelMarkedLogWeight
  rw [max_eq_left (by exact_mod_cast hn)]

theorem pratt_label_marked_log_weight_pos (n : ℕ) :
    0<prattLabelMarkedLogWeight n := by
  unfold prattLabelMarkedLogWeight
  have h : (1:ℝ)<max (n:ℝ) 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  exact div_pos (Real.log_pos h) (sub_pos.mpr h)

theorem pratt_label_marked_log_weight_antitone : Antitone prattLabelMarkedLogWeight := by
  intro a b hab
  let x : ℝ := max (a:ℝ) 2
  let y : ℝ := max (b:ℝ) 2
  have hx : 1<x := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hxy : x≤y := max_le_max_right 2 (by exact_mod_cast hab)
  have hx₀ : 0<x := by linarith
  have hy₀ : 0<y := hx₀.trans_le hxy
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hy₀ hx₀)
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hx₀)
  rw [Real.log_div hy₀.ne' hx₀.ne'] at h₁
  rw [Real.log_inv] at h₂
  change Real.log y/(y-1)≤Real.log x/(x-1)
  apply (div_le_div_iff₀ (by linarith : 0<y-1) (sub_pos.mpr hx)).mpr
  have hA := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hx.le)
  have hB := mul_le_mul_of_nonneg_right (show 1-x⁻¹≤Real.log x by linarith) (sub_nonneg.mpr hxy)
  have he : (y/x-1)*(x-1)=(1-x⁻¹)*(y-x) := by field_simp; ring
  rw [he] at hA
  nlinarith only [hA,hB]

theorem pratt_label_marked_abel_dominates
    (f g w : ℕ→ℝ) (K : ℝ) (hw : ∀ j,0≤w j) (hanti : Antitone w)
    (hFG : ∀ n, (∑ j∈Finset.range n,f j)≤K*(∑ j∈Finset.range n,g j)) (n : ℕ) :
    (∑ j∈Finset.range n,w j*f j)≤K*(∑ j∈Finset.range n,w j*g j) := by
  have hF := Finset.sum_range_by_parts w f n
  have hG := Finset.sum_range_by_parts w g n
  simp only [smul_eq_mul] at hF hG
  rw [hF,hG]
  have h₁ := mul_le_mul_of_nonneg_left (hFG n) (hw (n-1))
  have h₂ : (∑ j∈Finset.range (n-1),(w (j+1)-w j)*(∑ i∈Finset.range (j+1),f i)) ≥
      K*(∑ j∈Finset.range (n-1),(w (j+1)-w j)*(∑ i∈Finset.range (j+1),g i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have H := mul_le_mul_of_nonpos_left (hFG (j+1)) (sub_nonpos.mpr (hanti (Nat.le_succ j)))
    nlinarith only [H]
  nlinarith only [h₁,h₂]

/-- Interior Abel decomposition, an exact signed lower endpoint and
positive mixture coefficients for all later prefixes. -/
theorem pratt_label_marked_abel_interval
    (f w : ℕ→ℝ) {m n : ℕ} (hmn : m<n) :
    (∑ j∈Finset.Ico m n,w j*f j)=
      w (n-1)*(∑ i∈Finset.range n,f i)-w m*(∑ i∈Finset.range m,f i)+
      ∑ j∈Finset.Ico m (n-1),(w j-w (j+1))*(∑ i∈Finset.range (j+1),f i) := by
  have H := Finset.sum_Ico_by_parts w f hmn
  simp only [smul_eq_mul] at H
  rw [H,sub_eq_add_neg,←Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms pratt_label_marked_log_weight_antitone
#print axioms pratt_label_marked_abel_dominates
#print axioms pratt_label_marked_abel_interval
end
end Pratt
