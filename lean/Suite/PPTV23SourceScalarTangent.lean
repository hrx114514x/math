import Suite.PPTV23SourceCleanMass

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves

def sourceSiteReturnKernel (μ : ℝ) : W→W→ℝ
  | .inl _,.inl _ => 0
  | .inl i,.inr j => if i=j.1 then μ else 0
  | .inr i,.inl j => if i.1=j then μ else 0
  | .inr i,.inr j => if i=j then (leaves:ℝ)*μ-μ else 0

def sourcePathDegree (i : Fin (n+1)) : ℕ :=
  (Finset.univ.filter (sourcePathAdjacent i)).card

def sourceRarePathKernel : W→W→ℝ
  | .inl i,.inl j => (if sourcePathAdjacent i j then 1 else 0) +
      (if i=j then 2-(sourcePathDegree i:ℝ) else 0)
  | .inl _,.inr _ => 0
  | .inr _,.inl _ => 0
  | .inr i,.inr j => if i=j then 2 else 0

theorem sourceSiteReturnKernel_rows (μ : ℝ) (i : W) :
    ∑ j,sourceSiteReturnKernel μ i j=(leaves:ℝ)*μ := by
  rw [Fintype.sum_sum_type]
  cases i with
  | inl i =>
    simp only [sourceSiteReturnKernel,Finset.sum_const_zero,zero_add,Fintype.sum_prod_type]
    have e (j : Fin (n+1)) : (∑ l : Fin leaves, if i=j then μ else 0) =
        if i=j then (leaves:ℝ)*μ else 0 := by
      by_cases h : i=j <;> simp [h,nsmul_eq_mul]
    simp_rw [e,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  | inr i => simp [sourceSiteReturnKernel]

theorem sourceSiteReturnKernel_nonneg (μ : ℝ) (hm : 0≤μ) (hL : 0<leaves) (i j : W) :
    0≤sourceSiteReturnKernel μ i j := by
  have e : (1:ℝ)≤leaves := by exact_mod_cast hL
  cases i <;> cases j <;> simp only [sourceSiteReturnKernel] <;>
    first | exact le_rfl | split <;> (first | exact le_rfl | exact hm | nlinarith)

theorem sourceRarePathKernel_rows (i : W) : ∑ j,sourceRarePathKernel i j=2 := by
  rw [Fintype.sum_sum_type]
  cases i with
  | inl i =>
    simp only [sourceRarePathKernel,Finset.sum_add_distrib,Finset.sum_const_zero,add_zero,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    simp [sourcePathDegree]
  | inr i => simp [sourceRarePathKernel]

theorem sourceRarePathKernel_nonneg (i j : W) : 0≤sourceRarePathKernel i j := by
  cases i <;> cases j
  · simp only [sourceRarePathKernel]
    apply add_nonneg
    · split <;> norm_num
    · split
      · exact sub_nonneg.mpr (by exact_mod_cast sourcePath_two_adjacent _)
      · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · simp only [sourceRarePathKernel]
    split <;> norm_num

theorem sourceWalk_unnormalized_split (δ μ ν c : ℝ)
    (hc : c≠0) (r : c=2*δ+(leaves:ℝ)*μ) (i j : W) :
    let q : W→W→ℝ := sourceWalkRate δ μ ν
    c*(cleanUniformizedRate q sourceWalkIsReset c i j+resetUniformizedRate q sourceWalkIsReset c i j)
      =sourceSiteReturnKernel μ i j+δ*sourceRarePathKernel i j := by
  dsimp only
  rw [uniformized_rate_partition]
  have same (i j : W) : c*(sourceWalkRate δ μ ν i j/c+(if i=j then 1-sourceExitRate (sourceWalkRate δ μ ν) i/c else 0)) =
      sourceWalkRate δ μ ν i j+(if i=j then c-sourceExitRate (sourceWalkRate δ μ ν) i else 0) := by
    by_cases h : i=j <;> simp [h] <;> field_simp <;> ring
  rw [same]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases e : i=j
      · subst j
        have no : ¬sourcePathAdjacent i i := by intro h; rcases h with p|p <;> omega
        have hsum : (∑ j : Fin (n+1),if sourcePathAdjacent i j then δ else 0)=
            (sourcePathDegree i:ℝ)*δ := by
          rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
          rfl
        simp only [sourceWalkRate,no,if_false,Sum.inl.injEq,if_true,zero_add,sourceWalk_main_exit,hsum,
          sourceSiteReturnKernel,sourceRarePathKernel,r]
        ring
      · simp only [sourceWalkRate,Sum.inl.injEq,if_neg e,add_zero,sourceSiteReturnKernel,sourceRarePathKernel,zero_add]
        split <;> simp
    | inr j => simp [sourceWalkRate,sourceSiteReturnKernel,sourceRarePathKernel]
  | inr i =>
    cases j with
    | inl j => simp [sourceWalkRate,sourceSiteReturnKernel,sourceRarePathKernel]
    | inr j =>
      by_cases e : i=j
      · subst j
        simp only [sourceWalkRate,Sum.inr.injEq,if_true,sourceWalk_leaf_exit,sourceSiteReturnKernel,
          sourceRarePathKernel,r]
        ring
      · simp [e,sourceWalkRate,sourceSiteReturnKernel,sourceRarePathKernel]

#print axioms sourceSiteReturnKernel_rows
#print axioms sourceRarePathKernel_rows
#print axioms sourceWalk_unnormalized_split
end
end LeanSuite.PPTSlot
