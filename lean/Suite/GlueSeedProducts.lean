import Suite.GlueSeedEdge
import Mathlib.LinearAlgebra.Matrix.Block

namespace LeanSuite.GlueSeed
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0

/-- The resolvents used for the original product directions are invertible
at every nonzero parameter (determinant exactly its Nth power). -/
theorem shift_resolvent_det (n : ℕ) (a : ℂ) (adj : Bool) :
    ((a • 1 - (if adj then (shift n)ᴴ else shift n)) :
      Matrix (Fin (n+1)) (Fin (n+1)) ℂ).det = a^(n+1) := by
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    a • 1 - (if adj then (shift n)ᴴ else shift n)
  have hd (i : Fin (n+1)) : M i i = a := by
    cases adj <;> simp [M,Matrix.one_apply, Matrix.conjTranspose_apply,shift_apply]
  have hs : ∏ i : Fin (n+1), M i i = a^(n+1) := by simp [hd]
  change M.det = a^(n+1)
  rw [← hs]
  cases adj
  · apply Matrix.det_of_lowerTriangular
    intro i j h
    change i.val < j.val at h
    have hne : i ≠ j := by intro e; subst j; omega
    have hn : ¬ i.val=j.val+1 := by omega
    simp [M,Matrix.one_apply,hne,shift_apply,hn]
  · apply Matrix.det_of_upperTriangular
    intro i j h
    change j.val < i.val at h
    have hne : i ≠ j := by intro e; subst j; omega
    have hn : ¬ j.val=i.val+1 := by omega
    simp [M,Matrix.one_apply,hne,Matrix.conjTranspose_apply,shift_apply,hn]

theorem shift_resolvent_solve (n : ℕ) (a : ℂ) (ha : a ≠ 0) (adj : Bool)
    (f : Fin (n+1) → ℂ) (hf : f ≠ 0) :
    ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧
      ∀ i, a*z i = ((if adj then (shift n)ᴴ else shift n) *ᵥ z) i + f i := by
  let S : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := if adj then (shift n)ᴴ else shift n
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := a • 1 - S
  have hM : IsUnit M.det := by
    change IsUnit ((a • 1 - (if adj then (shift n)ᴴ else shift n)) :
      Matrix (Fin (n+1)) (Fin (n+1)) ℂ).det
    rw [shift_resolvent_det]
    exact (pow_ne_zero _ ha).isUnit
  let z := M⁻¹ *ᵥ f
  have hh : M *ᵥ z = f := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  refine ⟨z, ?_, ?_⟩
  · intro h
    apply hf
    rw [h,Matrix.mulVec_zero] at hh
    exact hh.symm
  · intro i
    have hi := congrFun hh i
    rw [show M = a • 1-S by rfl,Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact sub_eq_iff_eq_add'.mp hi

theorem shift_seed_product_families (n : ℕ) (hn : 3 ≤ n) (a : ℂ) (ha : a ≠ 0) :
    (∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ productVec 1 a z ∈
      LinearMap.range (seed (shift n) (uCol n)).mulVecLin) ∧
    (∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ productVec 1 a z ∈
      LinearMap.range (ptFirst (seed (shift n) (uCol n))).mulVecLin) := by
  have hu : (fun i => uCol n i ()) ≠ 0 := by
    intro h
    have hh := congrFun h 0
    norm_num [uCol] at hh
  have hv : (fun i => vCol n i ()) ≠ 0 := by
    intro h
    have hh := congrFun h 0
    norm_num [vCol] at hh
  obtain ⟨z,hz,hs⟩ := shift_resolvent_solve n a ha true _ hu
  obtain ⟨w,hw,hs'⟩ := shift_resolvent_solve n a ha false _ hv
  refine ⟨⟨z,hz,(shift_range_first _ _).mpr ?_⟩,⟨w,hw,(shift_range_transposed _ (by omega) _).mpr ?_⟩⟩
  · refine ⟨1,fun i => ?_⟩
    simpa [Function.comp_def,productVec] using hs i
  · refine ⟨1,fun i => ?_⟩
    simpa [Function.comp_def,productVec] using hs' i

theorem shift_seed_distinct_slopes (n : ℕ) (a b c : ℂ) (z w : Fin (n+1) → ℂ)
    (hz : z ≠ 0) (h : productVec 1 a z = c • productVec 1 b w) : a = b := by
  have htop (i : Fin (n+1)) : z i = c*w i := by
    simpa [productVec] using congrFun h (.inl i)
  have hbottom (i : Fin (n+1)) : a*z i = c*(b*w i) := by
    simpa [productVec] using congrFun h (.inr i)
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  apply mul_right_cancel₀ hi
  rw [hbottom, htop]
  ring

#print axioms shift_seed_product_families
#print axioms shift_seed_distinct_slopes
end LeanSuite.GlueSeed
