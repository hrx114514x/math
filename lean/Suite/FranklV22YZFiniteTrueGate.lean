import Suite.FranklV22YZSecondPhysicalDual
namespace FranklV22YZActualSecondPlane
open Real Set Finset
theorem finite_true_gate_threshold_tests {I : Type*} [Fintype I] (w x : I→ℝ) (P : ℝ)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    (∀ t : ℝ,(gAbove w x t)^2+(gBelow w x t)^2/(1-aAbove w x t)≤P) ↔
    ((∀ i,(gAbove w x (x i))^2+(gBelow w x (x i))^2/(1-aAbove w x (x i))≤P) ∧
      (gAbove w x 2)^2+(gBelow w x 2)^2/(1-aAbove w x 2)≤P) := by
  classical
  constructor
  · intro H
    exact ⟨fun i=>H (x i),H 2⟩
  · intro H t
    let C : Finset ℝ := (univ.filter fun i=>t≤x i).image x
    obtain ⟨v,hv,hcell⟩ : ∃ v : ℝ, ((∃ i,v=x i) ∨ v=2) ∧ ∀ i,t≤x i ↔ v≤x i := by
      by_cases hn : C.Nonempty
      · let v := C.min' hn
        have hv : v∈C := C.min'_mem _
        obtain ⟨j,hj,hjv⟩ := mem_image.mp hv
        have hJ := (mem_filter.mp hj).2
        refine ⟨x j,Or.inl ⟨j,rfl⟩,fun i=>⟨?_,fun h=>hJ.trans h⟩⟩
        intro h
        rw [hjv]
        exact C.min'_le _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩,rfl⟩)
      · refine ⟨2,Or.inr rfl,fun i=>⟨?_,?_⟩⟩
        · intro h
          exact (hn ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩,rfl⟩⟩).elim
        · intro h
          linarith [(hx i).2]
    have A : gAbove w x t=gAbove w x v := by
      unfold gAbove WAvg
      exact sum_congr rfl (fun i _=>by simp only [hcell i])
    have B : gBelow w x t=gBelow w x v := by
      unfold gBelow WAvg
      exact sum_congr rfl (fun i _=>by simp only [hcell i])
    have D : aAbove w x t=aAbove w x v := by
      unfold aAbove WAvg
      exact sum_congr rfl (fun i _=>by simp only [hcell i])
    rw [A,B,D]
    rcases hv with ⟨i,rfl⟩|rfl
    · exact H.1 i
    · exact H.2
#print axioms finite_true_gate_threshold_tests

theorem weighted_gate_of_finite_cell_tests {I C : Type*} [Fintype I] [Fintype C]
    (w : I→ℝ) (x : I→ℝ) (v : C→I→ℝ) (a p : C→ℝ) (P : ℝ)
    (ha : ∀ k,0≤a k) (hA : ∑ k,a k=1) (hv : ∀ k i,0≤v k i)
    (hV : ∀ k,∑ i,v k i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hMix : ∀ i,∑ k,a k*v k i=w i) (hP : (∑ k,a k*p k)≤P)
    (hTest : ∀ k i,(gAbove (v k) x (x i))^2+
       (gBelow (v k) x (x i))^2/(1-aAbove (v k) x (x i))≤p k)
    (hEmpty : ∀ k,(gAbove (v k) x 2)^2+
       (gBelow (v k) x 2)^2/(1-aAbove (v k) x 2)≤p k) :
    ∀ t : ℝ,(gAbove w x t)^2+(gBelow w x t)^2/(1-aAbove w x t)≤P := by
  intro t
  apply common_gate_dominates_actual_threshold w x v a P t ha hA hv hV hx hMix
  refine le_trans (sum_le_sum ?_) hP
  intro k _
  apply mul_le_mul_of_nonneg_left _ (ha k)
  exact ((finite_true_gate_threshold_tests (v k) x (p k) hx).2 ⟨hTest k,hEmpty k⟩) t
#print axioms weighted_gate_of_finite_cell_tests
end FranklV22YZActualSecondPlane
