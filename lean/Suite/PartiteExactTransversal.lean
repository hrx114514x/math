import Suite.PartiteVectorMoment
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators InnerProductSpace
namespace LeanSuite.PartiteVectorMoment

/-- Exact-transversal second moment directly on weighted edge incidences.
The first argument records the unique hit of each edge; `outside` records
its remaining vertices. Thus different hit classes in a clique have
intersecting outside sets. No capacity or normalization is assumed. -/
theorem transversal_incidence_moment {β ι V : Type*} [Fintype β] [Fintype ι] [Fintype V]
    [DecidableEq ι] [DecidableEq V]
    (hit : β → ι) (outside : β → Finset V) (y : β → ℝ) (m : ℝ)
    (hy : ∀ e, 0 ≤ y e)
    (hm : ∀ i, (∑ e, if hit e = i then y e else 0) ≤ m)
    (clique : ∀ e f, hit e ≠ hit f → ∃ v ∈ outside e, v ∈ outside f) :
    (∑ e, y e)^2 ≤
      (∑ v, (∑ e, if v ∈ outside e then y e else 0)^2) +
        (max (2*m-(∑ e, y e)) 0)^2 := by
  classical
  let iv (e : β) : EuclideanSpace ℝ V :=
    (EuclideanSpace.equiv V ℝ).symm fun v => if v ∈ outside e then 1 else 0
  let w (i : ι) (e : β) : ℝ := if hit e = i then y e else 0
  let z (i : ι) : ℝ := ∑ e, w i e
  let W (i : ι) : EuclideanSpace ℝ V := ∑ e, w i e • iv e
  have hw (i : ι) (e : β) : 0 ≤ w i e := by
    unfold w
    split <;> simp [hy]
  have dot_ge (e f : β) (h : hit e ≠ hit f) : 1 ≤ ⟪iv e, iv f⟫_ℝ := by
    obtain ⟨v,he,hf⟩ := clique e f h
    have heq : ⟪iv e, iv f⟫_ℝ =
        ∑ p : V, (if p ∈ outside e then (1:ℝ) else 0) *
          (if p ∈ outside f then 1 else 0) := by
      rw [PiLp.inner_apply]
      simp [iv, RCLike.inner_apply, mul_comm]
    rw [heq]
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun p : V => (if p ∈ outside e then (1:ℝ) else 0) *
        (if p ∈ outside f then 1 else 0))
      (fun p _ => mul_nonneg (by split <;> norm_num) (by split <;> norm_num))
      (Finset.mem_univ v)
    simpa [he, hf] using hs
  have crossed (i j : ι) (hij : i ≠ j) : z i * z j ≤ ⟪W i, W j⟫_ℝ := by
    unfold z W
    simp only [Finset.sum_mul, Finset.mul_sum, sum_inner, inner_sum]
    apply Finset.sum_le_sum
    intro f _
    apply Finset.sum_le_sum
    intro e _
    by_cases he : hit e = i
    · by_cases hf : hit f = j
      · have hn : hit e ≠ hit f := by simpa [he,hf] using hij
        have hq := mul_le_mul_of_nonneg_left (dot_ge e f hn) (mul_nonneg (hw i e) (hw j f))
        simp only [real_inner_smul_left, real_inner_smul_right]
        nlinarith only [hq]
      · simp [w,hf]
    · simp [w,he]
  have hmass : ∑ i, z i = ∑ e, y e := by
    unfold z
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [w]
  have hsum : (∑ i, W i) = ∑ e, y e • iv e := by
    unfold W
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_smul]
    congr 1
    simp [w]
  have hnrm : ‖∑ i, W i‖^2 = ∑ v, (∑ e, if v ∈ outside e then y e else 0)^2 := by
    rw [hsum, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    change (EuclideanSpace.projₗ (𝕜 := ℝ) v) (∑ e, y e • iv e) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : v ∈ outside e <;> simp [iv, h]
  have h := transversal_vector_moment z W m (fun i => Finset.sum_nonneg fun e _ => hw i e) hm crossed
  rwa [hmass, hnrm] at h

#print axioms transversal_incidence_moment
end LeanSuite.PartiteVectorMoment
