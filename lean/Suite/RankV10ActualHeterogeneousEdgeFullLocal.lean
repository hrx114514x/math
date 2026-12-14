import Suite.RankV10ActualHeterogeneousEdgeRectangleRank
namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 2700000

/-- Full support of each actual local rectangle implies full support
of the heterogeneous total on both actual local direct sums. -/
theorem actual_dependent_rectangles_full_both_local_supports
    {K : Type*} [Fintype K] {I J : K→Type*}
    [∀ i,Fintype (I i)] [∀ i,Fintype (J i)]
    (X : Matrix ((Σ k,I k)×(Σ k,J k)) ((Σ k,I k)×(Σ k,J k)) ℂ)
    (hX : ActualDiagonalRectangleSupport X)
    (hI : ∀ k,let E := actualDependentRectangleEmbedding I J k
      ∀ x : I k→ℂ,(∀ y : J k→ℂ,(X.submatrix E E)*ᵥ(fun p : I k×J k=>x p.1*y p.2)=0)→x=0)
    (hJ : ∀ k,let E := actualDependentRectangleEmbedding I J k
      ∀ y : J k→ℂ,(∀ x : I k→ℂ,(X.submatrix E E)*ᵥ(fun p : I k×J k=>x p.1*y p.2)=0)→y=0) :
    (∀ x : (Σ k,I k)→ℂ,(∀ y : (Σ k,J k)→ℂ,
      X*ᵥ(fun p : (Σ k,I k)×(Σ k,J k)=>x p.1*y p.2)=0)→x=0) ∧
    (∀ y : (Σ k,J k)→ℂ,(∀ x : (Σ k,I k)→ℂ,
      X*ᵥ(fun p : (Σ k,I k)×(Σ k,J k)=>x p.1*y p.2)=0)→y=0) := by
  classical
  constructor
  · intro x hx
    funext p
    rcases p with ⟨k,i⟩
    have h : (fun u=>x ⟨k,u⟩)=0 := by
      apply hI k
      intro y
      let Y (x : Σ k,J k) := if h : x.1=k then y (cast (congrArg J h) x.2) else 0
      let w (p : (Σ k,I k)×(Σ k,J k)) := x p.1*Y p.2
      let ek := actualDependentRectangleEmbedding I J k
      have rw0 : w ∘ ek=(fun p : I k×J k=>x ⟨k,p.1⟩*y p.2) := by
        funext p
        simp [w,Y,ek,actualDependentRectangleEmbedding]
      funext p
      rw [←rw0,←actual_dependent_rectangle_mulVec_restricted X hX k w p]
      exact congrFun (hx Y) (ek p)
    exact congrFun h i
  · intro y hy
    funext p
    rcases p with ⟨k,i⟩
    have h : (fun u=>y ⟨k,u⟩)=0 := by
      apply hJ k
      intro x
      let X0 (p : Σ k,I k) := if h : p.1=k then x (cast (congrArg I h) p.2) else 0
      let w (p : (Σ k,I k)×(Σ k,J k)) := X0 p.1*y p.2
      let ek := actualDependentRectangleEmbedding I J k
      have rw0 : w ∘ ek=(fun p : I k×J k=>x p.1*y ⟨k,p.2⟩) := by
        funext p
        simp [w,X0,ek,actualDependentRectangleEmbedding]
      funext p
      rw [←rw0,←actual_dependent_rectangle_mulVec_restricted X hX k w p]
      exact congrFun (hy X0) (ek p)
    exact congrFun h i

#print axioms actual_dependent_rectangles_full_both_local_supports
end PPTRank
