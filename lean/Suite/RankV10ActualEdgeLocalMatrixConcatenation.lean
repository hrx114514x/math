import Suite.RankV10ActualHeterogeneousRectangleAssembly
import Suite.RankV10ActualEdgeDirectLocalCoordinates
import Mathlib.Data.Matrix.Kronecker
namespace PPTRank
open scoped Matrix BigOperators Kronecker
set_option maxHeartbeats 2900000

def actualConcatenatedLocalMatrix {K A : Type*} {I : K→Type*}
    (L : ∀ k,Matrix A (I k) ℂ) : Matrix A (Σ k,I k) ℂ :=
  fun a p=>L p.1 a p.2

theorem actual_concatenated_local_matrix_is_genuine_linear_change
    {K A : Type*} [Fintype K] [Fintype A] {I : K→Type*} [∀ i,Fintype (I i)]
    (M : ∀ k,Matrix A (I k) ℂ)
    (inj : ∀ k,Function.Injective (M k).mulVecLin)
    (span : (⨆ k,LinearMap.range (M k).mulVecLin)=⊤)
    (dim : (∑ k,Module.finrank ℂ (LinearMap.range (M k).mulVecLin))=Fintype.card A) :
    ∃ L : ((Σ k,I k)→ℂ) ≃ₗ[ℂ] (A→ℂ),∀ x,L x=(actualConcatenatedLocalMatrix M)*ᵥx := by
  classical
  let V (k : K) := LinearMap.range (M k).mulVecLin
  have d : (∑ k,Module.finrank ℂ (V k))=Module.finrank ℂ (A→ℂ) := by
    rwa [Module.finrank_fintype_fun_eq_card]
  obtain ⟨T,eval,_⟩ := actual_saturated_support_family_has_literal_direct_coordinates V span d
  let G (x : (Σ k,I k)→ℂ) (k : K) : V k :=
    ⟨(M k)*ᵥ(fun i=>x ⟨k,i⟩),LinearMap.mem_range_self (M k).mulVecLin _⟩
  have exact (x : (Σ k,I k)→ℂ) : T (G x)=(actualConcatenatedLocalMatrix M)*ᵥx := by
    rw [eval]
    funext a
    rw [Finset.sum_apply]
    change ∑ k,((M k)*ᵥ(fun i=>x ⟨k,i⟩)) a = ∑ j : (Σ k,I k),M j.1 a j.2*x j
    rw [Fintype.sum_sigma]
    rfl
  have hinj : Function.Injective (actualConcatenatedLocalMatrix M).mulVecLin := by
    intro x y H
    have h : T (G x)=T (G y) := by rw [exact,exact]; exact H
    have eq := T.injective h
    funext p
    have h' := congrArg (fun z : V p.1=>(z:A→ℂ)) (congrFun eq p.1)
    have key : (fun i=>x ⟨p.1,i⟩)=(fun i=>y ⟨p.1,i⟩) := inj p.1 h'
    exact congrFun key p.2
  have hsurj : Function.Surjective (actualConcatenatedLocalMatrix M).mulVecLin := by
    intro y
    let q := T.symm y
    choose v hv using (fun k=>(q k).property)
    let x (p : Σ k,I k) := v p.1 p.2
    have h : G x=q := by
      funext k
      apply Subtype.ext
      exact hv k
    refine ⟨x,?_⟩
    change (actualConcatenatedLocalMatrix M)*ᵥx=y
    rw [←exact,h,T.apply_symm_apply]
  exact ⟨LinearEquiv.ofBijective _ ⟨hinj,hsurj⟩,fun _=>rfl⟩

theorem actual_local_coordinate_concatenation_restricts_to_constituent_tensor_map
    {K A B : Type*} [Fintype K] {I J : K→Type*}
    [∀ k,Fintype (I k)] [∀ k,Fintype (J k)]
    (L : ∀ k,Matrix A (I k) ℂ) (R : ∀ k,Matrix B (J k) ℂ) (k : K) :
    ((actualConcatenatedLocalMatrix L) ⊗ₖ (actualConcatenatedLocalMatrix R))*
      (actualDependentRectangleExtractor k)ᴴ=L k ⊗ₖ R k := by
  classical
  ext p q
  let E := actualDependentRectangleEmbedding I J k
  let D := (actualConcatenatedLocalMatrix L) ⊗ₖ (actualConcatenatedLocalMatrix R)
  change ∑ z,D p z*star (actualDependentRectangleExtractor k q z) =
    (L k ⊗ₖ R k) p q
  rw [Finset.sum_eq_single (E q)]
  · simp [D,E,actualDependentRectangleExtractor,actualConcatenatedLocalMatrix,Matrix.kronecker_apply,
      actualDependentRectangleEmbedding]
  · intro z _ hz
    simp [E,actualDependentRectangleExtractor,hz]
  · simp

/-- Exact expression of the embedded pieces as a single rectangular
block sum transported by the one pair of local coordinate maps. -/
theorem actual_heterogeneous_block_sum_under_one_pair_of_local_maps
    {K A B : Type*} [Fintype K] {I J : K→Type*}
    [∀ k,Fintype (I k)] [∀ k,Fintype (J k)]
    (D : ∀ k,Matrix (I k×J k) (I k×J k) ℂ)
    (L : ∀ k,Matrix A (I k) ℂ) (R : ∀ k,Matrix B (J k) ℂ) :
    let T := (actualConcatenatedLocalMatrix L) ⊗ₖ (actualConcatenatedLocalMatrix R)
    T*actualDependentRectangleBlockSum D*Tᴴ =
      ∑ k,(L k ⊗ₖ R k)*D k*(L k ⊗ₖ R k)ᴴ := by
  intro T
  rw [actual_dependent_rectangle_sum_global_congruence]
  apply Finset.sum_congr rfl
  intro k _
  change ((actualConcatenatedLocalMatrix L) ⊗ₖ (actualConcatenatedLocalMatrix R))*
    (actualDependentRectangleExtractor k)ᴴ*D k*(_ * (actualDependentRectangleExtractor k)ᴴ)ᴴ=_
  rw [actual_local_coordinate_concatenation_restricts_to_constituent_tensor_map]

#print axioms actual_concatenated_local_matrix_is_genuine_linear_change
#print axioms actual_local_coordinate_concatenation_restricts_to_constituent_tensor_map
#print axioms actual_heterogeneous_block_sum_under_one_pair_of_local_maps
end PPTRank
