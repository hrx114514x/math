import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 1900000

/-- Literal block diagonal map of a finite family of linear maps. -/
def linearBlockDiagonal
    {I : Type*} {A B : I → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)]
    (W : ∀ i, A i →ₗ[ℂ] B i) : (∀ i, A i) →ₗ[ℂ] (∀ i, B i) where
  toFun := fun a i => W i (a i)
  map_add' := by intro a b; funext i; exact map_add (W i) _ _
  map_smul' := by intro r a; funext i; exact map_smul (W i) _ _

/-- The actual range of a block diagonal map is the product of its
individual ranges, so the rank adds without B having equal block sizes. -/
theorem linear_block_diagonal_finrank_adds
    {I : Type*} [Fintype I] {A B : I → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)]
    [∀ i, FiniteDimensional ℂ (B i)]
    (W : ∀ i, A i →ₗ[ℂ] B i) :
    Module.finrank ℂ (LinearMap.range (linearBlockDiagonal W)) =
      ∑ i, Module.finrank ℂ (LinearMap.range (W i)) := by
  classical
  let F := linearBlockDiagonal W
  let D := LinearMap.range F
  have hf (q : D) (i : I) : q.1 i ∈ LinearMap.range (W i) := by
    obtain ⟨a,ha⟩ := q.2
    exact ⟨a i,congrFun ha i⟩
  let L : D →ₗ[ℂ] (∀ i, LinearMap.range (W i)) := {
    toFun := fun q i => ⟨q.1 i,hf q i⟩
    map_add' := fun _ _ => funext fun _ => Subtype.ext rfl
    map_smul' := fun _ _ => funext fun _ => Subtype.ext rfl
  }
  have hL : Function.Bijective L := by
    constructor
    · intro q q' he
      apply Subtype.ext
      funext i
      exact congrArg (fun f : ∀ i, LinearMap.range (W i) => (f i : B i)) he
    · intro q
      choose a ha using fun i => (q i).2
      refine ⟨⟨F a,⟨a,rfl⟩⟩,?_⟩
      funext i
      exact Subtype.ext (ha i)
  exact (LinearEquiv.ofBijective L hL).finrank_eq.trans (Module.finrank_pi_fintype ℂ)

#print axioms linear_block_diagonal_finrank_adds
end PPTRank
