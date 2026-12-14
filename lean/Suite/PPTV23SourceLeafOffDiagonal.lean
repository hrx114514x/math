import Suite.PPTV23UniformMassSymmetry
import Suite.PPTV23SourceSingleExcursionWeight

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)

theorem source_unmarked_other_into_leaf (K : ℕ) (q : W→W→ℝ) (c : ℝ) (i : W) (j : I×Fin leaves)
    (ne : i≠.inr j) : sourceUnmarkedRate K q c i (.inr j)=0 := by
  cases i with
  | inl i => exact source_unmarked_no_leaf K q c i j
  | inr i =>
    have e : i≠j := fun h => ne (congrArg Sum.inr h)
    simp [sourceUnmarkedRate,sourceWalkMark,cleanUniformizedRate,sourceWalkIsReset,e]

theorem source_unmarked_leaf_endpoint_zero (K : ℕ) (q : W→W→ℝ) (c t : ℝ)
    (i : W) (j : I×Fin leaves) (ne : i≠.inr j) :
    unmarkedContinuousMass (sourceUnmarkedRate K q c) c t i (.inr j)=0 := by
  have hz (k : ℕ) : pathMass (sourceUnmarkedRate K q c) k i (.inr j)=0 := by
    induction k with
    | zero => simp [pathMass,ne]
    | succ k ih =>
      rw [pathMass]
      apply Finset.sum_eq_zero
      intro u _
      by_cases e : u=.inr j
      · subst u
        simp [ih]
      · simp [source_unmarked_other_into_leaf K q c u j e]
  simp [unmarkedContinuousMass,hz]

theorem source_reset_propagates_to_any_main (δ μ ν c : ℝ)
    (hd : 0<δ) (hc : 0<c) (z : W) (i j : I) (s : ℕ) :
    let q : W→W→ℝ := sourceWalkRate δ μ ν
    let a := cleanUniformizedRate q sourceWalkIsReset c
    let b := resetUniformizedRate q sourceWalkIsReset c
    ScalarResetPath a b z s (.inl i) → ∃ l,ScalarResetPath a b z l (.inl j) := by
  dsimp only
  let q : W→W→ℝ := sourceWalkRate δ μ ν
  let a := cleanUniformizedRate q sourceWalkIsReset c
  let b := resetUniformizedRate q sourceWalkIsReset c
  intro p
  have hop (u v : I) (ad : sourcePathAdjacent u v) :
      0<a (.inl u) (.inl v)+b (.inl u) (.inl v) := by
    have ne : u≠v := by rintro rfl; rcases ad with h|h <;> omega
    dsimp only [a,b]
    rw [uniformized_rate_partition]
    simpa [q,sourceWalkRate,ad,ne] using div_pos hd hc
  have down : ∀ k ≤ i.val, ∀ y : I,y.val+k=i.val → ∃ l,ScalarResetPath a b z l (.inl y) := by
    intro k
    induction k with
    | zero =>
      intro _ y e
      have h : y=i := Fin.ext (by omega)
      subst y
      exact ⟨s,p⟩
    | succ k ih =>
      intro bk y e
      let v : I := ⟨y.val+1,by have h := i.isLt; omega⟩
      have e' : v.val+k=i.val := by dsimp [v]; omega
      obtain ⟨l,path⟩ := ih (by omega) v e'
      exact ⟨l+1,ScalarResetPath.step path (hop v y (Or.inr rfl))⟩
  obtain ⟨p0,base⟩ := down i.val le_rfl 0 (by simp)
  have up : ∀ k,∀ y : I,k=y.val → ∃ l,ScalarResetPath a b z l (.inl y) := by
    intro k
    induction k with
    | zero =>
      intro y e
      have h : y=0 := Fin.ext e.symm
      subst y
      exact ⟨p0,base⟩
    | succ k ih =>
      intro y e
      let v : I := ⟨k,by have h := y.isLt; omega⟩
      obtain ⟨l,path⟩ := ih v rfl
      exact ⟨l+1,ScalarResetPath.step path (hop v y (Or.inl e))⟩
  exact up j.val j rfl

theorem source_all_reset_reach (δ μ ν c : ℝ) (hd : 0<δ) (hm : 0<μ) (hc : 0<c)
    (leaf : 0<leaves) (i j : W) :
    let q : W→W→ℝ := sourceWalkRate δ μ ν
    let a := cleanUniformizedRate q sourceWalkIsReset c
    let b := resetUniformizedRate q sourceWalkIsReset c
    ∃ l,ScalarResetPath a b i l j := by
  dsimp only
  let q : W→W→ℝ := sourceWalkRate δ μ ν
  let a := cleanUniformizedRate q sourceWalkIsReset c
  let b := resetUniformizedRate q sourceWalkIsReset c
  have main (i : W) (j : I) : ∃ l,ScalarResetPath a b i l (.inl j) := by
    cases i with
    | inl i => exact sourceWalk_resetPath_from_main δ μ ν c hd hm hc leaf i j
    | inr i =>
      have p : 0<b (.inr i) (.inl i.1) := by
        simpa [b,q,resetUniformizedRate,sourceWalkIsReset,sourceWalkRate] using div_pos hm hc
      exact source_reset_propagates_to_any_main δ μ ν c hd hc (.inr i) i.1 j 1
        (ScalarResetPath.reset ScalarCleanPath.nil p)
  cases j with
  | inl j => exact main i j
  | inr j =>
    obtain ⟨l,p⟩ := main i j.1
    have h : 0<a (.inl j.1) (.inr j)+b (.inl j.1) (.inr j) := by
      dsimp only [a,b]
      rw [uniformized_rate_partition]
      simpa [q,sourceWalkRate] using div_pos hm hc
    exact ⟨l+1,ScalarResetPath.step p h⟩

#print axioms source_unmarked_leaf_endpoint_zero
#print axioms source_all_reset_reach
end
end LeanSuite.PPTSlot
