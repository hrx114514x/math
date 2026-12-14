import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

namespace PPTRank
set_option maxHeartbeats 1000000

/-- Once per-inner-vector common representative solutions are fixed
for every first input, a single linear correction map exists. The
actual correction is uniquely forced at any one injective residual
slice. The moved inner embedding remains injective when its original
image meets the old unused subspace only at zero. -/
theorem common_inner_representatives_are_linear
    {H B I F : Type*} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup I] [Module ℂ I] [AddCommGroup F] [Module ℂ F]
    (N : H → B →ₗ[ℂ] F) (V : Submodule ℂ B)
    (inc : I →ₗ[ℂ] B) (h₀ : H)
    (inj : Function.Injective ((N h₀).comp V.subtype))
    (hdis : ∀ x, inc x ∈ V → x = 0)
    (common : ∀ x : I, ∃ v : V, ∀ h, N h (inc x) = N h v.1) :
    ∃ S : I →ₗ[ℂ] V, (∀ h x, N h (inc x - (S x : B)) = 0) ∧
      Function.Injective (inc - V.subtype.comp S) := by
  classical
  choose v hv using common
  let S : I →ₗ[ℂ] V := {
    toFun := v
    map_add' x y := by
      apply inj
      change N h₀ (v (x+y) : B) = N h₀ ((v x : B) + (v y : B))
      rw [← hv (x+y) h₀, map_add inc, map_add (N h₀), hv x h₀, hv y h₀, map_add (N h₀)]
    map_smul' c x := by
      apply inj
      change N h₀ (v (c • x) : B) = N h₀ (c • (v x : B))
      rw [← hv (c • x) h₀, map_smul inc, map_smul (N h₀), hv x h₀, map_smul (N h₀)]
  }
  refine ⟨S,fun h x => ?_,?_⟩
  · rw [map_sub]
    exact sub_eq_zero.mpr (hv x h)
  · apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have h := LinearMap.mem_ker.mp hx
    change inc x - (S x : B) = 0 at h
    rw [sub_eq_zero] at h
    exact hdis x (h.symm ▸ (S x).2)

/-- The fixed change of inner representatives along a complementary
space is a genuine invertible linear coordinate change. -/
def triangular_inner_shift_equiv {I K : Type*} [AddCommGroup I] [Module ℂ I]
    [AddCommGroup K] [Module ℂ K] (S : I →ₗ[ℂ] K) : (I × K) ≃ₗ[ℂ] (I × K) where
  toFun p := (p.1,p.2 - S p.1)
  invFun p := (p.1,p.2 + S p.1)
  map_add' x y := by
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    apply Prod.ext
    · rfl
    · change b+d-S (a+c) = (b-S a)+(d-S c)
      rw [map_add]
      abel
  map_smul' c x := by
    rcases x with ⟨a,b⟩
    apply Prod.ext
    · rfl
    · change c • b - S (c • a) = c • (b-S a)
      rw [map_smul,smul_sub]
  left_inv x := by
    rcases x with ⟨a,b⟩
    simp
  right_inv x := by
    rcases x with ⟨a,b⟩
    simp

#print axioms common_inner_representatives_are_linear
#print axioms triangular_inner_shift_equiv
end PPTRank
