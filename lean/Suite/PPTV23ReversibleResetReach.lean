import Suite.PPTV23ReversibleResetCoefficient

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

inductive ScalarCleanPath (a : I→I→ℝ) (i : I) : ℕ→I→Prop
  | nil : ScalarCleanPath a i 0 i
  | step {n k j} : ScalarCleanPath a i n k → 0<a k j → ScalarCleanPath a i (n+1) j

inductive ScalarResetPath (a b : I→I→ℝ) (i : I) : ℕ→I→Prop
  | reset {n k j} : ScalarCleanPath a i n k → 0<b k j → ScalarResetPath a b i (n+1) j
  | step {n k j} : ScalarResetPath a b i n k → 0<a k j+b k j → ScalarResetPath a b i (n+1) j

theorem scalarCleanPath_mass_pos (a : I→I→ℝ) (ap : ∀ i j,0≤a i j)
    (i : I) {n : ℕ} {j : I} (path : ScalarCleanPath a i n j) : 0<pathMass a n i j := by
  induction path with
  | nil => simp [pathMass]
  | @step n k j _ w ih =>
    rw [pathMass]
    have b := Finset.single_le_sum (f := fun z => a z j*pathMass a n i z)
      (fun z _ => mul_nonneg (ap z j) (resetPathMass_nonneg a (fun _ _ => 0) ap (by simp) n i z).1)
      (Finset.mem_univ k)
    exact (mul_pos w ih).trans_le b

theorem scalarResetPath_mass_pos (a b : I→I→ℝ) (ap : ∀ i j,0≤a i j) (bp : ∀ i j,0≤b i j)
    (i : I) {n : ℕ} {j : I} (path : ScalarResetPath a b i n j) : 0<resetPathMass a b n i j := by
  induction path with
  | @reset n k j ep w =>
    rw [resetPathMass]
    have bound := Finset.single_le_sum
      (f := fun z => (a z j+b z j)*resetPathMass a b n i z+b z j*pathMass a n i z)
      (fun z _ => add_nonneg
        (mul_nonneg (add_nonneg (ap z j) (bp z j)) (resetPathMass_nonneg a b ap bp n i z).2)
        (mul_nonneg (bp z j) (resetPathMass_nonneg a b ap bp n i z).1))
      (Finset.mem_univ k)
    exact (add_pos_of_nonneg_of_pos
      (mul_nonneg (add_nonneg (ap k j) (bp k j)) (resetPathMass_nonneg a b ap bp n i k).2)
      (mul_pos w (scalarCleanPath_mass_pos a ap i ep))).trans_le bound
  | @step n k j ep w ih =>
    rw [resetPathMass]
    have bound := Finset.single_le_sum
      (f := fun z => (a z j+b z j)*resetPathMass a b n i z+b z j*pathMass a n i z)
      (fun z _ => add_nonneg
        (mul_nonneg (add_nonneg (ap z j) (bp z j)) (resetPathMass_nonneg a b ap bp n i z).2)
        (mul_nonneg (bp z j) (resetPathMass_nonneg a b ap bp n i z).1))
      (Finset.mem_univ k)
    exact (add_pos_of_pos_of_nonneg (mul_pos w ih)
      (mul_nonneg (bp k j) (resetPathMass_nonneg a b ap bp n i k).1)).trans_le bound

theorem resetContinuousMass_pos_of_resetPath (q : I→I→ℝ) (reset : I→I→Bool) (c t : ℝ)
    (hc : 0<c) (ht : 0<t) (hq : ∀ i j,0≤q i j) (hu : ∀ i,sourceExitRate q i≤c)
    (n : ℕ) (i j : I)
    (path : ScalarResetPath (cleanUniformizedRate q reset c) (resetUniformizedRate q reset c) i n j) :
    0<resetContinuousMass q reset c t i j := by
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
  have C := scalarResetPath_mass_pos a b ap bp i path
  have W : 0<poissonWeight (c*t) n := by unfold poissonWeight; positivity
  have S := resetContinuousMass_summable q reset c t hc ht.le hq hu i j
  have all (k : ℕ) : 0≤poissonWeight (c*t) k * resetPathMass a b k i j :=
    mul_nonneg (poissonWeight_nonneg _ (mul_nonneg hc.le ht.le) _) (resetPathMass_nonneg a b ap bp k i j).2
  have B := S.le_tsum n (fun k _ => all k)
  exact (mul_pos W C).trans_le B

#print axioms resetContinuousMass_pos_of_resetPath
end
end LeanSuite.PPTSlot
