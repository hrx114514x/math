import Suite.RankV10TensorRectangleDirectSumFree
namespace PPTRank
open scoped Matrix BigOperators Classical ComplexOrder
set_option maxHeartbeats 4700000
/-- Actual both-side tensor rectangle direct sum preserves PPT. -/
theorem tensor_rectangle_direct_sum_ppt
    {K I J : Type*} [Fintype K] [Fintype I] [Fintype J] [DecidableEq K]
    (X : K→Matrix (I×J) (I×J) ℂ)
    (psd : ∀ k,(X k).PosSemidef) (ppt : ∀ k,(partialFirst (X k)).PosSemidef) :
    (tensorRectangleDirectSum X).PosSemidef ∧ (partialFirst (tensorRectangleDirectSum X)).PosSemidef := by
  classical
  let R := (K×I)×(K×J)
  let D (k : K) : Matrix (I×J) R ℂ := fun p q =>
    if q.1.1=k ∧ q.2.1=k ∧ p=(q.1.2,q.2.2) then 1 else 0
  have hPSD (Y : K→Matrix (I×J) (I×J) ℂ) (hy : ∀ k,(Y k).PosSemidef) :
      (tensorRectangleDirectSum Y).PosSemidef := by
    have H (k : K) (p q : R) :
        ((D k)ᴴ*Y k*D k) p q =
        if p.1.1=k ∧ p.2.1=k ∧ q.1.1=k ∧ q.2.1=k then
          Y k (p.1.2,p.2.2) (q.1.2,q.2.2) else 0 := by
      by_cases hp₁ : p.1.1=k <;> by_cases hp₂ : p.2.1=k <;>
        by_cases hq₁ : q.1.1=k <;> by_cases hq₂ : q.2.1=k <;>
        simp [D,Matrix.mul_apply,Matrix.conjTranspose_apply,hp₁,hp₂,hq₁,hq₂,
          ite_mul,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq]
    have hEq : tensorRectangleDirectSum Y=∑ k,(D k)ᴴ*Y k*D k := by
      ext p q
      rw [Matrix.sum_apply]
      simp_rw [H]
      rw [Finset.sum_eq_single p.1.1]
      · simp [tensorRectangleDirectSum,eq_comm,and_assoc]
      · intro k _ hk
        exact if_neg (fun H => hk H.1.symm)
      · simp
    rw [hEq]
    generalize (Finset.univ : Finset K) = S
    induction S using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix R R ℂ).PosSemidef)
    | @insert k S hk ih =>
      rw [Finset.sum_insert hk]
      exact ((hy k).conjTranspose_mul_mul_same (D k)).add ih
  refine ⟨hPSD X psd,?_⟩
  have hPT : partialFirst (tensorRectangleDirectSum X)=tensorRectangleDirectSum (fun k => partialFirst (X k)) := by
    ext p q
    change tensorRectangleDirectSum X (q.1,p.2) (p.1,q.2)=_
    have he : (q.1.1=p.2.1 ∧ q.1.1=p.1.1 ∧ q.1.1=q.2.1) ↔
        (p.1.1=p.2.1 ∧ p.1.1=q.1.1 ∧ p.1.1=q.2.1) := by
      constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h2.symm.trans h1,h2.symm,h2.symm.trans h3⟩
    by_cases h : p.1.1=p.2.1 ∧ p.1.1=q.1.1 ∧ p.1.1=q.2.1
    · rw [tensorRectangleDirectSum,if_pos (he.mpr h),tensorRectangleDirectSum,if_pos h,h.2.1]
      rfl
    · rw [tensorRectangleDirectSum,if_neg (fun H => h (he.mp H)),tensorRectangleDirectSum,if_neg h]
  rw [hPT]
  exact hPSD _ ppt
#print axioms tensor_rectangle_direct_sum_ppt
end PPTRank

