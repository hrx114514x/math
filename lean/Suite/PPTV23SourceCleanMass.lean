import Suite.PPTV23SourceUnmarkedRates

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)

def sourceUnmarkedMain (K : ℕ) (q : W→W→ℝ) (c : ℝ) (i j : I) : ℝ :=
  sourceUnmarkedRate K q c (.inl i) (.inl j)

theorem source_unmarked_no_leaf (K : ℕ) (q : W→W→ℝ) (c : ℝ)
    (i : I) (j : I×Fin leaves) : sourceUnmarkedRate K q c (.inl i) (.inr j)=0 := by
  simp [sourceUnmarkedRate,sourceWalkMark,cleanUniformizedRate,sourceWalkIsReset]

theorem source_unmarked_path_main (K : ℕ) (q : W→W→ℝ) (c : ℝ) (s : ℕ) (i : I) :
    (∀ j : I×Fin leaves,pathMass (sourceUnmarkedRate K q c) s (.inl i) (.inr j)=0) ∧
    (∀ j,pathMass (sourceUnmarkedRate K q c) s (.inl i) (.inl j)=pathMass (sourceUnmarkedMain K q c) s i j) := by
  induction s with
  | zero => simp [pathMass]
  | succ s ih =>
    constructor
    · intro j
      simp only [pathMass,Fintype.sum_sum_type,source_unmarked_no_leaf,zero_mul,ih.1,mul_zero,Finset.sum_const_zero,add_zero]
    · intro j
      simp only [pathMass,Fintype.sum_sum_type,ih.1,ih.2,mul_zero,Finset.sum_const_zero,add_zero,sourceUnmarkedMain]

theorem source_unmarked_main_row (K : ℕ) (δ μ ν c : ℝ) (hd : 0≤δ) (hm : 0≤μ)
    (hn : 0≤ν) (hc : 0<c) (hu : ∀ i : W,sourceExitRate (sourceWalkRate δ μ ν) i≤c) (i : I) :
    let q : W→W→ℝ := sourceWalkRate δ μ ν
    (∑ j,sourceUnmarkedMain K q c i j)≤1-(leaves:ℝ)*μ/c := by
  dsimp only
  let q : W→W→ℝ := sourceWalkRate δ μ ν
  have ap (i j : W) : 0≤cleanUniformizedRate q sourceWalkIsReset c i j := by
    unfold cleanUniformizedRate
    apply add_nonneg
    · split
      · exact le_rfl
      · exact div_nonneg (sourceWalkRate_nonneg δ μ ν hd hm hn i j) hc.le
    · split
      · exact sub_nonneg.mpr ((div_le_one hc).mpr (hu i))
      · exact le_rfl
  calc
    _ ≤ ∑ j : I,cleanUniformizedRate q sourceWalkIsReset c (.inl i) (.inl j) := by
      apply Finset.sum_le_sum
      intro j _
      unfold sourceUnmarkedMain sourceUnmarkedRate
      split
      · exact ap _ _
      · exact le_rfl
    _ = _ := by
      simp only [q,cleanUniformizedRate,sourceWalkIsReset,Bool.false_eq_true,if_false,sourceWalkRate,
        Sum.inl.injEq,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
        ← Finset.sum_div,sourceWalk_main_exit]
      ring

theorem source_unmarked_main_no_shortcut (K : ℕ) (δ μ ν c : ℝ) (i j : I) (h : i.val+1<j.val) :
    sourceUnmarkedMain K (sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν) c i j=0 := by
  have neq : i≠j := fun e => by subst j; omega
  have e : ¬sourcePathAdjacent i j := by
    rintro (h0|h1) <;> omega
  simp [sourceUnmarkedMain,sourceUnmarkedRate,cleanUniformizedRate,sourceWalkIsReset,sourceWalkRate,e,neq]

theorem source_unmarked_main_forward (K : ℕ) (δ μ ν c : ℝ) (i j : I) (h : i.val+1=j.val)
    (not_mark : ¬K∣j.val) :
    sourceUnmarkedMain K (sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν) c i j=δ/c := by
  have neq : i≠j := fun e => by subst j; omega
  have e : sourcePathAdjacent i j := Or.inl h
  have b : j.val+1≠i.val := by omega
  simp [sourceUnmarkedMain,sourceUnmarkedRate,sourceWalkMark,cleanUniformizedRate,sourceWalkIsReset,
    sourceWalkRate,e,neq,h,b,not_mark]

#print axioms source_unmarked_path_main
#print axioms source_unmarked_main_row
#print axioms source_unmarked_main_forward
end
end LeanSuite.PPTSlot
