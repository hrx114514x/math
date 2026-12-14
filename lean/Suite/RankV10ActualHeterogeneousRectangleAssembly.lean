import Suite.RankV10ActualHeterogeneousEdgeConverse
namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 3000000

noncomputable def actualDependentRectangleExtractor
    {K : Type*} {I J : K→Type*} (k : K) :
    Matrix (I k×J k) ((Σ k,I k)×(Σ k,J k)) ℂ := by
  classical
  exact fun x y=>if y=actualDependentRectangleEmbedding I J k x then 1 else 0

noncomputable def actualDependentRectangleBlockSum
    {K : Type*} [Fintype K] {I J : K→Type*}
    [∀ k,Fintype (I k)] [∀ k,Fintype (J k)]
    (D : ∀ k,Matrix (I k×J k) (I k×J k) ℂ) :
    Matrix ((Σ k,I k)×(Σ k,J k)) ((Σ k,I k)×(Σ k,J k)) ℂ :=
  ∑ k,(actualDependentRectangleExtractor (I:=I) (J:=J) k)ᴴ*D k*actualDependentRectangleExtractor (I:=I) (J:=J) k

theorem actual_dependent_rectangle_push_zero_outside
    {K : Type*} {I J : K→Type*} [∀ k,Fintype (I k)] [∀ k,Fintype (J k)]
    (k : K) (D : Matrix (I k×J k) (I k×J k) ℂ)
    (p q : (Σ k,I k)×(Σ k,J k))
    (h : p∉Set.range (actualDependentRectangleEmbedding I J k) ∨
      q∉Set.range (actualDependentRectangleEmbedding I J k)) :
    ((actualDependentRectangleExtractor (I:=I) (J:=J) k)ᴴ*D*actualDependentRectangleExtractor (I:=I) (J:=J) k) p q=0 := by
  classical
  rcases h with h|h
  · rw [Matrix.mul_assoc]
    apply Finset.sum_eq_zero
    intro x _
    have hn : p≠actualDependentRectangleEmbedding I J k x := fun eq=>h ⟨x,eq.symm⟩
    change star (actualDependentRectangleExtractor (I:=I) (J:=J) k x p)*_ =0
    simp [actualDependentRectangleExtractor,hn]
  · apply Finset.sum_eq_zero
    intro x _
    have hn : q≠actualDependentRectangleEmbedding I J k x := fun eq=>h ⟨x,eq.symm⟩
    change _*actualDependentRectangleExtractor (I:=I) (J:=J) k x q=0
    simp [actualDependentRectangleExtractor,hn]

theorem actual_dependent_rectangle_push_readback
    {K : Type*} {I J : K→Type*} [∀ k,Fintype (I k)] [∀ k,Fintype (J k)]
    (k : K) (D : Matrix (I k×J k) (I k×J k) ℂ) :
    let E := actualDependentRectangleEmbedding I J k
    ((actualDependentRectangleExtractor (I:=I) (J:=J) k)ᴴ*D*actualDependentRectangleExtractor (I:=I) (J:=J) k).submatrix E E=D := by
  classical
  intro E
  ext p q
  let Q := actualDependentRectangleExtractor (I:=I) (J:=J) k
  have Qin (p q : I k×J k) : Q p (E q)=if q=p then 1 else 0 := by
    simp [Q,E,actualDependentRectangleExtractor,Function.Embedding.apply_eq_iff_eq]
  have hs (p q : I k×J k) : (D*Q) p (E q)=D p q := by
    simp [Matrix.mul_apply,Qin,Finset.sum_ite_eq']
  change (Qᴴ*D*Q) (E p) (E q)=D p q
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Qin,hs,ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem actual_dependent_rectangle_block_sum_exact_support
    {K : Type*} [Fintype K] {I J : K→Type*}
    [∀ k,Fintype (I k)] [∀ k,Fintype (J k)]
    (D : ∀ k,Matrix (I k×J k) (I k×J k) ℂ) :
    ActualDiagonalRectangleSupport (actualDependentRectangleBlockSum D) ∧
    ∀ k,let E := actualDependentRectangleEmbedding I J k
      (actualDependentRectangleBlockSum D).submatrix E E=D k := by
  classical
  constructor
  · intro p q nz
    have ex : ∃ k,((actualDependentRectangleExtractor (I:=I) (J:=J) k)ᴴ*D k*actualDependentRectangleExtractor (I:=I) (J:=J) k) p q≠0 := by
      by_contra! h
      apply nz
      rw [actualDependentRectangleBlockSum,Matrix.sum_apply]
      exact Finset.sum_eq_zero (fun k _=>h k)
    obtain ⟨k,h⟩ := ex
    have hp : p∈Set.range (actualDependentRectangleEmbedding I J k) := by
      by_contra no
      exact h (actual_dependent_rectangle_push_zero_outside k (D k) p q (Or.inl no))
    have hq : q∈Set.range (actualDependentRectangleEmbedding I J k) := by
      by_contra no
      exact h (actual_dependent_rectangle_push_zero_outside k (D k) p q (Or.inr no))
    obtain ⟨x,rfl⟩ := hp
    obtain ⟨y,rfl⟩ := hq
    exact ⟨rfl,rfl,rfl⟩
  · intro k E
    ext p q
    change (actualDependentRectangleBlockSum D) (E p) (E q)=_
    rw [actualDependentRectangleBlockSum,Matrix.sum_apply,Finset.sum_eq_single k]
    · exact congrArg (fun M : Matrix (I k×J k) (I k×J k) ℂ=>M p q)
        (actual_dependent_rectangle_push_readback k (D k))
    · intro j _ hj
      apply actual_dependent_rectangle_push_zero_outside j (D j) (E p) (E q)
      left
      rintro ⟨c,hc⟩
      exact hj (congrArg (fun p : (Σ k,I k)×(Σ k,J k)=>p.1.1) hc)
    · simp

/-- The concrete block sum is transported by the very same global
linear coordinate maps as the sum of its constituents. -/
theorem actual_dependent_rectangle_sum_global_congruence
    {K A B : Type*} [Fintype K] {I J : K→Type*}
    [∀ k,Fintype (I k)] [∀ k,Fintype (J k)]
    (D : ∀ k,Matrix (I k×J k) (I k×J k) ℂ)
    (T : Matrix (A×B) ((Σ k,I k)×(Σ k,J k)) ℂ) :
    T*actualDependentRectangleBlockSum D*Tᴴ =
      ∑ k,(T*(actualDependentRectangleExtractor (I:=I) (J:=J) k)ᴴ)*D k*(T*(actualDependentRectangleExtractor (I:=I) (J:=J) k)ᴴ)ᴴ := by
  classical
  simp only [actualDependentRectangleBlockSum,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.mul_assoc]

#print axioms actual_dependent_rectangle_block_sum_exact_support
#print axioms actual_dependent_rectangle_sum_global_congruence
end PPTRank
