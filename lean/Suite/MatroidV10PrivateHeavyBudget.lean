import Suite.MatroidV10PrivateMonomialLoss
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [Fintype V] [DecidableEq V]

/-- The actual Section 3 slack budget, indexed by labels and by slots. -/
theorem private_heavy_slack_double_count
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ) (p : V → ℝ)
    (hP : ∀ v,p v=rankLoad x (A.filter (fun a => v∈ed a))) :
    (∑ a ∈ A,x a*(∑ v ∈ ed a,(1-p v))) = ∑ v : V,p v*(1-p v) := by
  classical
  have hTerm (a : E) : (∑ v ∈ ed a,(1-p v)) =
      ∑ v : V,if v∈ed a then 1-p v else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [hTerm,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = (∑ a ∈ A.filter (fun a => v∈ed a),x a)*(1-p v) := by
      rw [Finset.sum_mul,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : v∈ed a <;> simp [h]
    _ = _ := by
      have hEq := hP v
      exact congrArg (fun a : ℝ => a*(1-p v)) hEq.symm

/-- Deleting every member that touches a ≤1/2-load slot costs at most
twice the actual sum of load-weighted slacks. -/
theorem private_light_label_mass_bound
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ) (p : V → ℝ)
    (hx : ∀ a∈A,0≤x a) (hP : ∀ v,p v≤1) :
    rankLoad x (A.filter (fun a => ∃ v∈ed a,p v≤1/2)) ≤
      2*(∑ a ∈ A,x a*(∑ v ∈ ed a,(1-p v))) := by
  classical
  unfold rankLoad
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  by_cases h : ∃ v∈ed a,p v≤1/2
  · rw [if_pos h]
    obtain ⟨v,hv,hpv⟩ := h
    have hS : 1-p v≤(∑ u ∈ ed a,(1-p u)) := Finset.single_le_sum (f := fun u => 1-p u) (fun u _ => sub_nonneg.mpr (hP u)) hv
    have h : (1:ℝ)≤2*(∑ u ∈ ed a,(1-p u)) := by linarith only [hS,hpv]
    nlinarith only [mul_le_mul_of_nonneg_right h (hx a ha)]
  · rw [if_neg h]
    exact mul_nonneg (by norm_num : (0:ℝ)≤2) (mul_nonneg (hx a ha)
      (Finset.sum_nonneg (fun u _ => sub_nonneg.mpr (hP u)) : 0≤∑ u ∈ ed a,(1-p u)))

/-- The convex penalty of the heavy slots is no more than four times
the original load-weighted slack budget. -/
theorem private_heavy_penalty_bound (p : V → ℝ)
    (hP : ∀ v,0≤p v ∧ p v≤1) :
    (∑ v ∈ (Finset.univ : Finset V).filter (fun v => 1/2<p v),(1-(p v)^2)) ≤
      4*(∑ v : V,p v*(1-p v)) := by
  classical
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases h : 1/2<p v
  · rw [if_pos h]
    have hF := mul_nonneg (show 0≤3*p v-1 by linarith) (sub_nonneg.mpr (hP v).2)
    nlinarith only [hF]
  · rw [if_neg h]
    exact mul_nonneg (by norm_num) (mul_nonneg (hP v).1 (sub_nonneg.mpr (hP v).2))

#print axioms private_heavy_slack_double_count
#print axioms private_light_label_mass_bound
#print axioms private_heavy_penalty_bound
end
end MatroidBounds
