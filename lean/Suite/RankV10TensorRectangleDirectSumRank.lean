import Suite.RankV10TensorRectangleDirectSumFree
import Suite.RankV10TilesIdempotentRank
namespace PPTRank
open scoped Matrix BigOperators Classical ComplexOrder
set_option maxHeartbeats 5000000
/-- Multiplying by the literal both-side direct sum is blockwise
on the matched rectangles; all other coordinates are annihilated. -/
theorem tensor_rectangle_direct_sum_mulVec
    {K I J : Type*} [Fintype K] [Fintype I] [Fintype J] [DecidableEq K]
    (X : K→Matrix (I×J) (I×J) ℂ)
    (z : ((K×I)×(K×J))→ℂ) (i j : K) (p : I) (q : J) :
    (tensorRectangleDirectSum X *ᵥ z) ((i,p),(j,q)) =
      if i=j then (X i *ᵥ (fun t : I×J => z ((i,t.1),(i,t.2)))) (p,q) else 0 := by
  classical
  by_cases h : i=j
  · subst j
    rw [if_pos rfl]
    let f : I×J ↪ (K×I)×(K×J) := ⟨fun t => ((i,t.1),(i,t.2)),fun u v h =>
      Prod.ext (congrArg (fun p : (K×I)×(K×J) => p.1.2) h) (congrArg (fun p : (K×I)×(K×J) => p.2.2) h)⟩
    let t : ((K×I)×(K×J))→ℂ := fun v => tensorRectangleDirectSum X ((i,p),(i,q)) v*z v
    have hTerm (v : I×J) : X i (p,q) v*z (f v)=t (f v) := by simp [t,f,tensorRectangleDirectSum]
    change (∑ v,t v) = ∑ v : I×J,X i (p,q) v*z (f v)
    symm
    simp_rw [hTerm]
    rw [←Finset.sum_map]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    by_cases h : i=v.1.1 ∧ i=v.2.1
    · exfalso
      apply hv
      exact Finset.mem_map.mpr ⟨(v.1.2,v.2.2),Finset.mem_univ _,Prod.ext (Prod.ext h.1 rfl) (Prod.ext h.2 rfl)⟩
    · simp [t,tensorRectangleDirectSum,h]
  · simp [Matrix.mulVec,dotProduct,tensorRectangleDirectSum,h]

/-- Matched tensor rectangles add exact ranks for idempotent summands. -/
theorem tensor_rectangle_direct_sum_rank_of_idempotents
    {K I J : Type*} [Fintype K] [Fintype I] [Fintype J] [DecidableEq K]
    (X : K→Matrix (I×J) (I×J) ℂ) (hX : ∀ k,X k*X k=X k) :
    Module.finrank ℂ (LinearMap.range (tensorRectangleDirectSum X).mulVecLin)=
      ∑ k,Module.finrank ℂ (LinearMap.range (X k).mulVecLin) := by
  classical
  let Y := tensorRectangleDirectSum X
  have hYn : Y*Y=Y := by
    apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_apply']
    apply LinearMap.ext
    intro z
    ext ⟨⟨i,p⟩,⟨j,q⟩⟩
    change ((Y*Y)*ᵥ z) ((i,p),(j,q))=(Y*ᵥ z) ((i,p),(j,q))
    rw [←Matrix.mulVec_mulVec]
    by_cases h : i=j
    · subst j
      simp only [Y,tensor_rectangle_direct_sum_mulVec,if_pos rfl,if_true]
      let w : I×J→ℂ := fun t => z ((i,t.1),(i,t.2))
      change (X i *ᵥ (X i *ᵥ w)) (p,q)=(X i *ᵥ w) (p,q)
      rw [Matrix.mulVec_mulVec,hX]
    · simp only [Y,tensor_rectangle_direct_sum_mulVec,if_neg h]
  have ht : Y.trace=∑ k,(X k).trace := by
    let f : K×(I×J) ↪ (K×I)×(K×J) := ⟨fun t => ((t.1,t.2.1),(t.1,t.2.2)),fun u v h =>
      Prod.ext (congrArg (fun p : (K×I)×(K×J) => p.1.1) h)
        (Prod.ext (congrArg (fun p : (K×I)×(K×J) => p.1.2) h) (congrArg (fun p : (K×I)×(K×J) => p.2.2) h))⟩
    have H (v : K×(I×J)) : X v.1 v.2 v.2=Y (f v) (f v) := by simp [Y,f,tensorRectangleDirectSum]
    change (∑ v,Y v v)=∑ k,∑ t : I×J,X k t t
    rw [←Fintype.sum_prod_type (fun v : K×(I×J) => X v.1 v.2 v.2)]
    symm
    simp_rw [H]
    have HK := Finset.sum_map (s:=(Finset.univ : Finset (K×(I×J)))) f (fun v => Y v v)
    exact HK.symm.trans (by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      by_cases hvv : v.1.1=v.2.1
      · exfalso
        apply hv
        exact Finset.mem_map.mpr ⟨(v.1.1,v.1.2,v.2.2),Finset.mem_univ _,Prod.ext rfl (Prod.ext hvv rfl)⟩
      · simp [Y,tensorRectangleDirectSum,hvv])
  rw [literal_matrix_idempotent_trace_finrank Y hYn] at ht
  simp_rw [fun k => literal_matrix_idempotent_trace_finrank (X k) (hX k)] at ht
  exact_mod_cast ht
#print axioms tensor_rectangle_direct_sum_mulVec
#print axioms tensor_rectangle_direct_sum_rank_of_idempotents
end PPTRank

