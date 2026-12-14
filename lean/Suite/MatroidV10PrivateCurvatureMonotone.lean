import Suite.MatroidV10PrivateLineDerivative
import Mathlib.Analysis.Convex.Deriv
namespace MatroidBounds

/-- Zero first derivative and nonnegative curvature on a feasible
segment imply the actual endpoint does not decrease the potential. -/
theorem private_positive_boundary_preserves_potential
    (f f' f'' : ℝ → ℝ) (t : ℝ) (ht : 0≤t)
    (hd : ∀ s,HasDerivAt f (f' s) s)
    (hdd : ∀ s,HasDerivAt f' (f'' s) s)
    (h0 : f' 0=0) (hCurv : ∀ s∈Set.Icc (0:ℝ) t,0≤f'' s) :
    f 0≤f t := by
  have hC : Convex ℝ (Set.Icc (0:ℝ) t) := convex_Icc _ _
  have hM' : MonotoneOn f' (Set.Icc (0:ℝ) t) := by
    apply monotoneOn_of_deriv_nonneg hC
    · exact (continuous_iff_continuousAt.mpr (fun s => (hdd s).continuousAt)).continuousOn
    · exact fun s _ => (hdd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hdd s).deriv]
      exact hCurv s (interior_subset hs)
  have hFirst (s : ℝ) (hs : s∈Set.Icc (0:ℝ) t) : 0≤f' s := by
    rw [← h0]
    exact hM' ⟨le_rfl,ht⟩ hs hs.1
  have hM : MonotoneOn f (Set.Icc (0:ℝ) t) := by
    apply monotoneOn_of_deriv_nonneg hC
    · exact (continuous_iff_continuousAt.mpr (fun s => (hd s).continuousAt)).continuousOn
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hd s).deriv]
      exact hFirst s (interior_subset hs)
  exact hM ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht

#print axioms private_positive_boundary_preserves_potential
end MatroidBounds
