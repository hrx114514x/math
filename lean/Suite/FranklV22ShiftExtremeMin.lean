import Suite.FranklV22ShiftThreeDirection
import Mathlib.Analysis.Convex.KreinMilman

namespace FranklV22ShiftExtremeMin
open Set Finset
variable {J : Type*} [Fintype J]

/-- A continuous concave functional on a compact set attains a minimum at
an extreme point, by applying the extreme-point lemma to the minimizer set. -/
theorem exists_extreme_min {S : Set (J→ℝ)} {f : (J→ℝ)→ℝ}
    (hc : IsCompact S) (hne : S.Nonempty) (hcont : Continuous f)
    (hconc : ConcaveOn ℝ S f) :
    ∃ p ∈ S.extremePoints ℝ, ∀ q∈S, f p≤f q := by
  obtain ⟨m, hm, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  let T := S ∩ f ⁻¹' {f m}
  have ht : IsCompact T := hc.inter_right (isClosed_singleton.preimage hcont)
  have he : IsExtreme ℝ S T := by
    refine ⟨inter_subset_left,?_⟩
    intro p hp q hq z hz hseg
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hseg
    have h1 : f m≤f p := hmin hp
    have h2 : f m≤f q := hmin hq
    have h3 := hconc.2 hp hq ha.le hb.le hab
    have h4 : f (a • p+b • q)=f m := hz.2
    rw [h4] at h3
    change a*f p+b*f q≤f m at h3
    have hc' : a*(f p-f m)+b*(f q-f m)≤0 := by
      nlinarith only [h3, congrArg (fun t => t*f m) hab]
    refine ⟨⟨hp,?_⟩,⟨hq,?_⟩⟩
    · change f p=f m
      refine h1.antisymm' ((sub_nonpos.mp (?_ : f p-f m≤0)))
      apply nonpos_of_mul_nonpos_left _ ha
      linarith only [hc',mul_nonneg hb.le (sub_nonneg.mpr h2)]
    · change f q=f m
      refine h2.antisymm' ((sub_nonpos.mp (?_ : f q-f m≤0)))
      apply nonpos_of_mul_nonpos_left _ hb
      linarith only [hc',mul_nonneg ha.le (sub_nonneg.mpr h1)]
  obtain ⟨p,hp⟩ := ht.extremePoints_nonempty (show T.Nonempty from ⟨m,hm,rfl⟩)
  refine ⟨p,he.extremePoints_subset_extremePoints hp,?_⟩
  intro q hq
  have hh : f p=f m := (extremePoints_subset hp).2
  rw [hh]
  exact hmin hq

end FranklV22ShiftExtremeMin
#print axioms FranklV22ShiftExtremeMin.exists_extreme_min
