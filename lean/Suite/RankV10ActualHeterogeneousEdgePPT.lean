import Suite.RankV10ActualHeterogeneousEdgeRectangles
namespace PPTRank
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 3300000

theorem actual_dependent_rectangles_psd_of_psd_each
    {K : Type*} [Fintype K] {I J : K→Type*}
    [∀ i,Fintype (I i)] [∀ i,Fintype (J i)]
    (X : Matrix ((Σ k,I k)×(Σ k,J k)) ((Σ k,I k)×(Σ k,J k)) ℂ)
    (hX : ActualDiagonalRectangleSupport X)
    (psd : ∀ k,let E := actualDependentRectangleEmbedding I J k
      (X.submatrix E E).PosSemidef) :
    X.PosSemidef := by
  classical
  let A := ((Σ k,I k)×(Σ k,J k))
  let E (k : K) := actualDependentRectangleEmbedding I J k
  let B (k : K) := X.submatrix (E k) (E k)
  have rectOf (p q : A) (nz : X p q≠0) : ∃ (k : K) (x y : I k×J k),E k x=p∧E k y=q := by
    obtain ⟨L,P,Q⟩ := hX p q nz
    obtain ⟨x,hx⟩ := actual_dependent_rectangle_embedding_contains_common_labels p.1.1 p rfl L.symm
    obtain ⟨y,hy⟩ := actual_dependent_rectangle_embedding_contains_common_labels p.1.1 q P.symm Q.symm
    exact ⟨p.1.1,x,y,hx,hy⟩
  have herm : X.IsHermitian := by
    ext p q
    by_cases h : ∃ (k : K) (x y : I k×J k),E k x=p∧E k y=q
    · obtain ⟨k,x,y,rfl,rfl⟩ := h
      exact congrArg (fun M : Matrix (I k×J k) (I k×J k) ℂ=>M x y) (psd k).1.eq
    · have l : X p q=0 := not_not.mp (fun n=>h (rectOf p q n))
      have r : X q p=0 := not_not.mp (fun n=>by
        obtain ⟨k,x,y,hx,hy⟩ := rectOf q p n
        exact h ⟨k,y,x,hy,hx⟩)
      change star (X q p)=X p q
      rw [r,l,star_zero]
  refine ⟨herm,?_⟩
  intro w
  let F : (Σ k,I k×J k) ↪ A :=
    ⟨fun p=>E p.1 p.2,by
      rintro ⟨k,x⟩ ⟨l,y⟩ h
      have H : k=l := congrArg (fun q : A=>q.1.1) h
      subst l
      have hxy : x=y := (E k).injective h
      subst y
      rfl⟩
  let G (p : A) := star (w p)*(X*ᵥw) p
  have add : (∑ p,G p)=∑ p : (Σ k,I k×J k),G (F p) := by
    rw [←Finset.sum_map]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hf
    have ne : p.1.1≠p.2.1 := fun hh=>by
      obtain ⟨u,hu⟩ := actual_dependent_rectangle_embedding_contains_common_labels p.1.1 p rfl hh.symm
      exact hf (Finset.mem_map.mpr ⟨⟨p.1.1,u⟩,Finset.mem_univ _,hu⟩)
    change star (w p)*(X*ᵥw) p=0
    rw [actual_dependent_rectangle_mulVec_off_diagonal X hX w p ne,mul_zero]
  change 0≤∑ p,G p
  rw [add,Fintype.sum_sigma]
  apply Finset.sum_nonneg
  intro k _
  have H (p : I k×J k) : G (F ⟨k,p⟩)=star ((w ∘ E k) p)*((B k)*ᵥ(w ∘ E k)) p := by
    change star (w (E k p))*(X*ᵥw) (E k p)=_
    rw [actual_dependent_rectangle_mulVec_restricted X hX k w p]
    rfl
  simp only [H]
  exact (psd k).2 (w ∘ E k)

theorem actual_dependent_rectangles_ppt_of_ppt_each
    {K : Type*} [Fintype K] {I J : K→Type*}
    [∀ i,Fintype (I i)] [∀ i,Fintype (J i)]
    (X : Matrix ((Σ k,I k)×(Σ k,J k)) ((Σ k,I k)×(Σ k,J k)) ℂ)
    (hX : ActualDiagonalRectangleSupport X)
    (psd : ∀ k,let E := actualDependentRectangleEmbedding I J k
      (X.submatrix E E).PosSemidef)
    (ppt : ∀ k,let E := actualDependentRectangleEmbedding I J k
      (partialFirst (X.submatrix E E)).PosSemidef) :
    X.PosSemidef ∧ (partialFirst X).PosSemidef := by
  refine ⟨actual_dependent_rectangles_psd_of_psd_each X hX psd,?_⟩
  have supp : ActualDiagonalRectangleSupport (partialFirst X) := by
    intro p q nz
    have h : X (q.1,p.2) (p.1,q.2)≠0 := nz
    obtain ⟨a,b,c⟩ := hX _ _ h
    exact ⟨b.symm.trans a,b.symm,b.symm.trans c⟩
  apply actual_dependent_rectangles_psd_of_psd_each _ supp
  intro k
  exact ppt k

#print axioms actual_dependent_rectangles_psd_of_psd_each
#print axioms actual_dependent_rectangles_ppt_of_ppt_each
end PPTRank
