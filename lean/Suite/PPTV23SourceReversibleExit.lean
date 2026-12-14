import Suite.PPTV23SourceReversibleGraph
import Mathlib.Data.Fintype.Sum

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

theorem sourceWalk_main_exit {n leaves : ℕ} (δ μ ν : ℝ) (i : Fin (n+1)) :
    sourceExitRate (sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν) (.inl i) =
      (∑ j : Fin (n+1), if sourcePathAdjacent i j then δ else 0)+(leaves:ℝ)*μ := by
  unfold sourceExitRate
  rw [Fintype.sum_sum_type]
  simp only [sourceWalkRate,Fintype.sum_prod_type]
  have e (j : Fin (n+1)) : (∑ l : Fin leaves, if i=j then μ else 0) =
      if i=j then (leaves:ℝ)*μ else 0 := by
    by_cases h : i=j <;> simp [h,nsmul_eq_mul]
  simp_rw [e,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem sourceWalk_leaf_exit {n leaves : ℕ} (δ μ ν : ℝ) (i : Fin (n+1)×Fin leaves) :
    sourceExitRate (sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν) (.inr i) = μ+ν := by
  unfold sourceExitRate
  rw [Fintype.sum_sum_type]
  simp [sourceWalkRate]

theorem sourcePath_two_adjacent {n : ℕ} (i : Fin (n+1)) :
    (Finset.univ.filter (sourcePathAdjacent i)).card ≤ 2 := by
  let l : Finset (Fin (n+1)) := Finset.univ.filter (fun j => i.val+1=j.val)
  let r : Finset (Fin (n+1)) := Finset.univ.filter (fun j => j.val+1=i.val)
  have le : l.card≤1 := by
    rw [Finset.card_le_one]
    intro j hj k hk
    apply Fin.ext
    exact (Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2
  have re : r.card≤1 := by
    rw [Finset.card_le_one]
    intro j hj k hk
    apply Fin.ext
    have e := (Finset.mem_filter.mp hj).2
    have f := (Finset.mem_filter.mp hk).2
    change j.val+1=i.val at e
    change k.val+1=i.val at f
    omega
  have eq : Finset.univ.filter (sourcePathAdjacent i)=l∪r := by
    ext j
    simp [l,r,sourcePathAdjacent]
  rw [eq]
  exact (Finset.card_union_le _ _).trans (by omega)

theorem sourceWalk_main_exit_le {n leaves : ℕ} (δ μ ν : ℝ) (d : 0≤δ) (i : Fin (n+1)) :
    sourceExitRate (sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν) (.inl i)
      ≤ 2*δ + (leaves:ℝ)*μ := by
  rw [sourceWalk_main_exit]
  apply add_le_add_right
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sourcePath_two_adjacent i) d

#print axioms sourceWalk_main_exit_le
#print axioms sourceWalk_leaf_exit
end
end LeanSuite.PPTSlot
