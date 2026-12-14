import Suite.MatroidPressureFullWitness
import Suite.MatroidPressureCone
import Mathlib.Tactic.Ring

namespace MatroidPressure
open scoped BigOperators

theorem sampled_color_marginal (e : Elem) :
    (∑ c ∈ (Finset.range 293).filter (fun c => e ∈ colorSet c), (1:ℚ)/293) =
      (126/293)*x e := by
  simp only [Finset.sum_const,nsmul_eq_mul,color_labeled_count,x]
  ring

/-- The finite pressure obstruction, consolidated as one user-facing theorem.
    Positive extreme x, exact separate (not joint) closure laws, impossibility
    of a real basis-cone separator, and a genuine small common rounding. -/
theorem original_pressure_obstruction :
    (∀ e, 0 < xr e) ∧ InColorPolytope xr ∧
    (∀ a b, InColorPolytope a → InColorPolytope b →
      (∀ e, xr e = (a e+b e)/2) → a = xr ∧ b = xr) ∧
    (∀ i, (∑ t ∈ BundleDomain i, BundleLaw i t) = 1) ∧
    (∀ i t, t ∈ BundleDomain i → 0 < BundleLaw i t →
      ColorIndependent i (assembleColor t)) ∧
    (∀ i j e, e ∈ coloredBlock i j →
      (∑ t ∈ (BundleDomain i).filter (fun t => e ∈ assembleColor t), BundleLaw i t) = x e/(501/100) ∧
      (501/100 : ℚ) *
        (∑ t ∈ (BundleDomain i).filter (fun t =>
          colorRank i (insert e (assembleColor t)) = colorRank i (assembleColor t)), BundleLaw i t) =
        (localPressure ⟨(bundleRow i j).val % 129, Nat.mod_lt _ (by decide)⟩ e.val : ℚ)/20) ∧
    (∀ a : Elem → ℝ, (∀ e, 0 ≤ a e) → (∃ e, 0 < a e) → InBasisCones a →
      (∑ e : Elem, a e * (1-5*xr e)) ≤ 0 → False) ∧
    (∀ c ∈ Finset.range 293, CommonIndependent (colorSet c)) ∧
    (∀ e, (∑ c ∈ (Finset.range 293).filter (fun c => e ∈ colorSet c), (1:ℚ)/293) = (126/293)*x e) ∧
    (293/126 : ℚ) < 5 := by
  refine ⟨xr_positive,xr_in_six_color,?_,fun i => (bundle_probability i).2,
    bundle_assembled_independent,assembled_local_marginals,no_basis_cone_separator,
    fun c _ => colorSet_common_independent c,sampled_color_marginal,dilation_below_five⟩
  intro a b ha hb hmid
  exact xr_extreme a b ((block_polytope_iff_color a).mpr ha)
    ((block_polytope_iff_color b).mpr hb) hmid

#print axioms original_pressure_obstruction
end MatroidPressure
