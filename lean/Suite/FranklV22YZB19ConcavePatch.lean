import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace FranklV22YZB19ConcavePatch
open Set

noncomputable def sec (f : ℝ→ℝ) (x y : ℝ) := (f y-f x)/(y-x)

theorem sec_combine (f : ℝ→ℝ) {x y z : ℝ} (XY : x<y) (YZ : y<z) :
    sec f x z*(z-x) = sec f x y*(y-x)+sec f y z*(z-y) := by
  unfold sec
  field_simp [(sub_pos.mpr XY).ne',(sub_pos.mpr YZ).ne',(sub_pos.mpr (XY.trans YZ)).ne']

theorem sec_between (f : ℝ→ℝ) {x y z : ℝ} (XY : x<y) (YZ : y<z)
    (H : sec f y z ≤ sec f x y) :
    sec f y z ≤ sec f x z ∧ sec f x z ≤ sec f x y := by
  have U := sec_combine f XY YZ
  constructor
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr (XY.trans YZ))
    have A := mul_le_mul_of_nonneg_right H (sub_nonneg.mpr XY.le)
    nlinarith only [U,A]
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr (XY.trans YZ))
    have A := mul_le_mul_of_nonneg_right H (sub_nonneg.mpr YZ.le)
    nlinarith only [U,A]

theorem concave_patch_on_closed {a e b : ℝ} (f : ℝ→ℝ) (m : ℝ)
    (L : ConcaveOn ℝ (Icc a e) f) (R : ConcaveOn ℝ (Icc e b) f)
    (Left : ∀ x∈Icc a e, x<e → m≤sec f x e)
    (Right : ∀ y∈Icc e b, e<y → sec f e y≤m) :
    ConcaveOn ℝ (Icc a b) f := by
  apply concaveOn_of_slope_anti_adjacent (convex_Icc _ _)
  intro x y z X Z XY YZ
  change sec f y z ≤ sec f x y
  by_cases H : z≤e
  · exact L.slope_anti_adjacent ⟨X.1,(XY.trans YZ).le.trans H⟩ ⟨Z.1,H⟩ XY YZ
  by_cases K : e≤x
  · exact R.slope_anti_adjacent ⟨K,X.2⟩ ⟨K.trans (XY.trans YZ).le,Z.2⟩ XY YZ
  have xe := lt_of_not_ge K
  have ez := lt_of_not_ge H
  rcases lt_trichotomy y e with G|G|G
  · have A := (Right z ⟨ez.le,Z.2⟩ ez).trans
      (Left y ⟨X.1.trans XY.le,G.le⟩ G)
    exact (sec_between f G ez A).2.trans
      (L.slope_anti_adjacent ⟨X.1,xe.le⟩ ⟨X.1.trans xe.le,le_rfl⟩ XY G)
  · subst y
    exact (Right z ⟨ez.le,Z.2⟩ ez).trans (Left x ⟨X.1,xe.le⟩ xe)
  · have A := (Right y ⟨G.le,YZ.le.trans Z.2⟩ G).trans (Left x ⟨X.1,xe.le⟩ xe)
    exact (R.slope_anti_adjacent ⟨le_rfl,ez.le.trans Z.2⟩ ⟨ez.le,Z.2⟩ G YZ).trans
      (sec_between f xe G A).1

end FranklV22YZB19ConcavePatch
#print axioms FranklV22YZB19ConcavePatch.concave_patch_on_closed

