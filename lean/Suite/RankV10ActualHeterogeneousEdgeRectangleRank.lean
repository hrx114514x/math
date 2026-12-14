import Suite.RankV10ActualHeterogeneousEdgeRectangles
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 2900000

/-- The total range is linearly equivalent to the product of the
actual heterogeneous constituent ranges. This is a range result,
not an assumption that block ranks add. -/
theorem actual_dependent_rectangles_have_exact_range_product
    {K : Type*} [Fintype K] {I J : K→Type*}
    [∀ i,Fintype (I i)] [∀ i,Fintype (J i)]
    (X : Matrix ((Σ k,I k)×(Σ k,J k)) ((Σ k,I k)×(Σ k,J k)) ℂ)
    (hX : ActualDiagonalRectangleSupport X) :
    let E (k : K) := actualDependentRectangleEmbedding I J k
    let B (k : K) := X.submatrix (E k) (E k)
    ∃ R : LinearMap.range X.mulVecLin ≃ₗ[ℂ] (∀ k,LinearMap.range (B k).mulVecLin),
      ∀ x k p,(R x k : I k×J k→ℂ) p=(x:((Σ k,I k)×(Σ k,J k))→ℂ) (E k p) := by
  classical
  intro E B
  let A := (Σ k,I k)×(Σ k,J k)
  let R0 (k : K) : LinearMap.range X.mulVecLin→ₗ[ℂ](I k×J k→ℂ) :=
    { toFun := fun v p=>(v:A→ℂ) (E k p),map_add' := fun _ _=>rfl,map_smul' := fun _ _=>rfl }
  have Rmem (k : K) (v : LinearMap.range X.mulVecLin) :
      R0 k v∈LinearMap.range (B k).mulVecLin := by
    obtain ⟨x,h⟩ := v.property
    refine ⟨x ∘ E k,?_⟩
    funext p
    exact (actual_dependent_rectangle_mulVec_restricted X hX k x p).symm.trans (congrFun h (E k p))
  let R := LinearMap.pi (fun k=> (R0 k).codRestrict _ (Rmem k))
  have rev (x : LinearMap.range X.mulVecLin) (k : K) (p : I k×J k) :
      (R x k : I k×J k→ℂ) p=(x:A→ℂ) (E k p) := rfl
  have rInj : Function.Injective R := by
    intro x y h
    apply Subtype.ext
    funext p
    by_cases same : p.1.1=p.2.1
    · obtain ⟨u,hu⟩ := actual_dependent_rectangle_embedding_contains_common_labels p.1.1 p rfl same.symm
      rw [←hu,←rev x,←rev y]
      exact congrFun (congrArg (fun x : LinearMap.range (B p.1.1).mulVecLin=>(x:I p.1.1×J p.1.1→ℂ))
        (congrFun h p.1.1)) u
    · obtain ⟨u,hu⟩ := x.property
      obtain ⟨v,hv⟩ := y.property
      rw [←hu,←hv]
      change (X*ᵥu) p=(X*ᵥv) p
      rw [actual_dependent_rectangle_mulVec_off_diagonal X hX u p same,
        actual_dependent_rectangle_mulVec_off_diagonal X hX v p same]
  have rSurj : Function.Surjective R := by
    intro x
    choose z hz using (fun k=>(x k).property)
    let w (p : A) := if h : p.1.1=p.2.1 then
      z p.1.1 (p.1.2,cast (congrArg J h.symm) p.2.2) else 0
    have read (k : K) : w ∘ E k=z k := by
      funext p
      simp [w,E,actualDependentRectangleEmbedding]
    refine ⟨⟨X.mulVecLin w,⟨w,rfl⟩⟩,?_⟩
    funext k
    apply Subtype.ext
    funext p
    rw [rev]
    change (X*ᵥw) (E k p)=(x k : I k×J k→ℂ) p
    rw [actual_dependent_rectangle_mulVec_restricted X hX k w p]
    exact congrFun (show (B k).mulVecLin (w ∘ E k)=(x k:I k×J k→ℂ) by rw [read,hz]) p
  let T := LinearEquiv.ofBijective R ⟨rInj,rSurj⟩
  exact ⟨T,rev⟩

theorem actual_dependent_rectangles_matrix_rank_adds
    {K : Type*} [Fintype K] {I J : K→Type*}
    [∀ i,Fintype (I i)] [∀ i,Fintype (J i)]
    (X : Matrix ((Σ k,I k)×(Σ k,J k)) ((Σ k,I k)×(Σ k,J k)) ℂ)
    (hX : ActualDiagonalRectangleSupport X) :
    Module.finrank ℂ (LinearMap.range X.mulVecLin)=
      ∑ k,Module.finrank ℂ (LinearMap.range
        (X.submatrix (actualDependentRectangleEmbedding I J k) (actualDependentRectangleEmbedding I J k)).mulVecLin) := by
  obtain ⟨e,_⟩ := actual_dependent_rectangles_have_exact_range_product X hX
  rw [e.finrank_eq,Module.finrank_pi_fintype]

#print axioms actual_dependent_rectangles_have_exact_range_product
#print axioms actual_dependent_rectangles_matrix_rank_adds
end PPTRank
