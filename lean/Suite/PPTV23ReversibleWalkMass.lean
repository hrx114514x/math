import Suite.PPTV23ReversibleResetWalkSeries

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem pathMass_reset_partition (a b : I→I→ℝ) (n : ℕ) (i j : I) :
    pathMass (fun i j => a i j+b i j) n i j =
      pathMass a n i j + resetPathMass a b n i j := by
  induction n generalizing j with
  | zero => simp [pathMass,resetPathMass]
  | succ n ih =>
    simp only [pathMass,resetPathMass,ih,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem pathMass_conserves (a : I→I→ℝ) (ha : ∀ i,∑ j,a i j=1) (n : ℕ) (i : I) :
    (∑ j,pathMass a n i j)=1 := by
  induction n with
  | zero => simp [pathMass]
  | succ n ih =>
    simp only [pathMass]
    rw [Finset.sum_comm]
    simpa only [← Finset.sum_mul,ha,one_mul] using ih

theorem uniformized_rate_partition (q : I→I→ℝ) (reset : I→I→Bool) (c : ℝ) (i j : I) :
    cleanUniformizedRate q reset c i j + resetUniformizedRate q reset c i j =
      q i j/c + if i=j then 1-sourceExitRate q i/c else 0 := by
  cases h : reset i j <;> simp [cleanUniformizedRate,resetUniformizedRate,h,add_comm]

theorem uniformized_mass_conserves (q : I→I→ℝ) (reset : I→I→Bool) (c : ℝ) (i : I) :
    (∑ j,(cleanUniformizedRate q reset c i j + resetUniformizedRate q reset c i j))=1 := by
  simp_rw [uniformized_rate_partition]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos (Finset.mem_univ _),← Finset.sum_div]
  unfold sourceExitRate
  ring

theorem uniformized_pathMass_split_bounds (q : I→I→ℝ) (reset : I→I→Bool) (c : ℝ)
    (hc : 0<c) (hq : ∀ i j,0≤q i j) (hu : ∀ i,sourceExitRate q i≤c)
    (n : ℕ) (i j : I) :
    let a := cleanUniformizedRate q reset c
    let b := resetUniformizedRate q reset c
    0≤pathMass a n i j ∧ 0≤resetPathMass a b n i j ∧ pathMass a n i j+resetPathMass a b n i j≤1 := by
  dsimp only
  let a := cleanUniformizedRate q reset c
  let b := resetUniformizedRate q reset c
  have rate (i j : I) : 0≤q i j/c := div_nonneg (hq i j) hc.le
  have hold (i : I) : 0≤1-sourceExitRate q i/c :=
    sub_nonneg.mpr ((div_le_one hc).mpr (hu i))
  have ap : ∀ i j,0≤a i j := by
    intro i j
    unfold a cleanUniformizedRate
    apply add_nonneg <;> split <;> simp [rate,hold]
  have bp : ∀ i j,0≤b i j := by
    intro i j
    unfold b resetUniformizedRate
    split <;> simp [rate]
  obtain ⟨xa,xb⟩ := resetPathMass_nonneg a b ap bp n i j
  refine ⟨xa,xb,?_⟩
  rw [← pathMass_reset_partition]
  have m := pathMass_conserves (fun k l => a k l+b k l) (uniformized_mass_conserves q reset c) n i
  rw [← m]
  apply Finset.single_le_sum (f := fun l => pathMass (fun k l => a k l+b k l) n i l) _ (Finset.mem_univ _)
  intro k _
  change 0≤pathMass (fun u v => a u v+b u v) n i k
  rw [pathMass_reset_partition]
  exact add_nonneg (resetPathMass_nonneg a b ap bp n i k).1 (resetPathMass_nonneg a b ap bp n i k).2

#print axioms uniformized_pathMass_split_bounds
end
end LeanSuite.PPTSlot
