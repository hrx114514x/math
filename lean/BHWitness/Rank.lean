import BHWitness.RankMod

namespace BHWitness
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem mat_map (R S : Type) [Ring R] [Ring S] (f : R →+* S) :
    (mat R).map f = mat S := by
  funext v e
  by_cases h : e ∈ inc v <;> simp [Matrix.map_apply, mat, h]

theorem cast_injective_of_modular_injective
    {n K R : Type} [Fintype n] [DecidableEq n] [Field K] [Field R] [CharZero R]
    (m : Matrix n n ℤ) (mK : Matrix n n K) (mR : Matrix n n R)
    (hK : (Int.castRingHom K).mapMatrix m = mK)
    (hR : (Int.castRingHom R).mapMatrix m = mR)
    (h : Function.Injective mK.mulVec) : Function.Injective mR.mulVec := by
  have hmK : mK.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det mK).mp (Matrix.mulVec_injective_iff_isUnit.mp h)).ne_zero
  have hm : m.det ≠ 0 := by
    intro hz
    apply hmK
    rw [← hK, ← RingHom.map_det, hz, map_zero]
  have hmR : mR.det ≠ 0 := by
    intro hz
    apply hm
    rw [← hR, ← RingHom.map_det] at hz
    exact Int.cast_eq_zero.mp hz
  exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det mR).mpr hmR.isUnit)

theorem lifted_injective (R : Type) [Field R] [CharZero R] :
    Function.Injective (mat R).mulVec :=
  cast_injective_of_modular_injective (mat ℤ) (mat Q) (mat R)
    (mat_map ℤ Q (Int.castRingHom Q)) (mat_map ℤ R (Int.castRingHom R)) finite_field_inj

/-- The actual rational incidence equations have a unique solution. -/
theorem only_tight (a : I → ℚ) (h : ∀ v, (∑ e ∈ inc v, a e) = 1) :
    a = x := by
  apply lifted_injective ℚ
  funext v
  rw [mat_times, mat_times, h, all_tight]

/-- Midpoint criterion for being a basic (extreme) fractional matching. -/
def Basic (a : I → ℚ) : Prop :=
  ∀ b c : I → ℚ, Feasible b → Feasible c →
    (∀ e, a e = (b e + c e) / 2) → b = a ∧ c = a

theorem x_basic : Basic x := by
  intro b c hb hc hbc
  have hS (v : I) : (∑ e ∈ inc v, b e) + (∑ e ∈ inc v, c e) = 2 := by
    have hv := all_tight v
    simp_rw [hbc] at hv
    rw [← Finset.sum_div, Finset.sum_add_distrib] at hv
    linarith
  constructor
  · apply only_tight
    intro v
    linarith [hS v, hb.2 v, hc.2 v]
  · apply only_tight
    intro v
    linarith [hS v, hb.2 v, hc.2 v]

/-- A concrete positive basic witness at which the Bansal–Harris local rule stalls. -/
theorem BH_conjecture_2_4_counterexample :
    Feasible x ∧ Basic x ∧ (∀ e, 0 < x e) ∧
    (∀ e, 1 < ∑ f ∈ closed e, disc (pts f).card * x f) := by
  refine ⟨x_feasible, x_basic, x_pos, fun e => ?_⟩
  simp_rw [← discount_is_actual_rank]
  exact stuck e

#print axioms lifted_injective
#print axioms x_basic
#print axioms BH_conjecture_2_4_counterexample

end BHWitness
