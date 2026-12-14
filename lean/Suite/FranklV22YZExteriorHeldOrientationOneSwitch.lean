import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace FranklV22YZExteriorHistoricalSeed
open Real Set

/-- Source 87d9 one-large-coordinate step after the curvature computation:
a derivative which starts at zero and first increases and then decreases
cannot give an interior value smaller than both endpoint values. -/
theorem endpoint_min_of_one_switch_curvature {a b s : ℝ} {g v W : ℝ→ℝ}
    (ab : a<b) (as : a≤s) (sb : s≤b)
    (G : ContinuousOn g (Icc a b))
    (V : ∀ x∈Ico a b,HasDerivAt g (v x) x)
    (C : ∀ x∈Ico a b,HasDerivAt v (W x) x)
    (V0 : v a=0)
    (WP : ∀ x∈Ioo a s,0≤W x) (WN : ∀ x∈Ioo s b,W x≤0)
    (x : ℝ) (X : x∈Icc a b) :
    min (g a) (g b)≤g x := by
  by_cases xb : x=b
  · rw [xb]
    exact min_le_right _ _
  · have xB : x<b := lt_of_le_of_ne X.2 xb
    have pos (y : ℝ) (ya : a≤y) (yb : y<b) (ys : y≤s) : 0≤v y := by
      have CV : ContinuousOn v (Icc a y) := fun z Z=>
        (C z ⟨Z.1,Z.2.trans_lt yb⟩).continuousAt.continuousWithinAt
      have DV : DifferentiableOn ℝ v (interior (Icc a y)) := by
        rw [interior_Icc]
        intro z Z
        exact (C z ⟨Z.1.le,Z.2.trans yb⟩).differentiableAt.differentiableWithinAt
      have M := monotoneOn_of_deriv_nonneg (convex_Icc a y) CV DV (by
        rw [interior_Icc]
        intro z Z
        rw [(C z ⟨Z.1.le,Z.2.trans yb⟩).deriv]
        exact WP z ⟨Z.1,Z.2.trans_le ys⟩)
      simpa [V0] using M ⟨le_rfl,ya⟩ ⟨ya,le_rfl⟩ ya
    have anti (y z : ℝ) (sy : s≤y) (yz : y≤z) (zb : z<b) : v z≤v y := by
      have CV : ContinuousOn v (Icc y z) := fun t T=>
        (C t ⟨as.trans (sy.trans T.1),T.2.trans_lt zb⟩).continuousAt.continuousWithinAt
      have DV : DifferentiableOn ℝ v (interior (Icc y z)) := by
        rw [interior_Icc]
        intro t T
        exact (C t ⟨as.trans (sy.trans T.1.le),T.2.trans zb⟩).differentiableAt.differentiableWithinAt
      have M := antitoneOn_of_deriv_nonpos (convex_Icc y z) CV DV (by
        rw [interior_Icc]
        intro t T
        rw [(C t ⟨as.trans (sy.trans T.1.le),T.2.trans zb⟩).deriv]
        exact WN t ⟨sy.trans_lt T.1,T.2.trans zb⟩)
      exact M ⟨le_rfl,yz⟩ ⟨yz,le_rfl⟩ yz
    have Gpos (P : ∀ y∈Ioo a x,0≤v y) : g a≤g x := by
      have M := monotoneOn_of_deriv_nonneg (convex_Icc a x)
        (G.mono (Icc_subset_Icc_right X.2)) (by
          rw [interior_Icc]
          intro y Y
          exact (V y ⟨Y.1.le,Y.2.trans xB⟩).differentiableAt.differentiableWithinAt) (by
          rw [interior_Icc]
          intro y Y
          rw [(V y ⟨Y.1.le,Y.2.trans xB⟩).deriv]
          exact P y Y)
      exact M ⟨le_rfl,X.1⟩ ⟨X.1,le_rfl⟩ X.1
    by_cases xs : x≤s
    · exact (min_le_left _ _).trans (Gpos (fun y Y=>pos y Y.1.le (Y.2.trans xB) (Y.2.le.trans xs)))
    · by_cases v0 : 0≤v x
      · apply (min_le_left _ _).trans
        apply Gpos
        intro y Y
        by_cases ys : y≤s
        · exact pos y Y.1.le (Y.2.trans xB) ys
        · exact v0.trans (anti y x (le_of_not_ge ys) Y.2.le xB)
      · apply (min_le_right _ _).trans
        have M := antitoneOn_of_deriv_nonpos (convex_Icc x b)
          (G.mono (Icc_subset_Icc_left X.1)) (by
            rw [interior_Icc]
            intro y Y
            exact (V y ⟨X.1.trans Y.1.le,Y.2⟩).differentiableAt.differentiableWithinAt) (by
            rw [interior_Icc]
            intro y Y
            rw [(V y ⟨X.1.trans Y.1.le,Y.2⟩).deriv]
            exact (anti x y (le_of_not_ge xs) Y.1.le Y.2).trans (le_of_not_ge v0))
        exact M ⟨le_rfl,X.2⟩ ⟨X.2,le_rfl⟩ X.2

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.endpoint_min_of_one_switch_curvature
