import Suite.RankV10TensorRectangleDirectSumFree
namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 2400000

def actualDependentRectangleEmbedding
    {K : Type*} (I J : K→Type*) (k : K) :
    I k×J k ↪ (Σ k,I k)×(Σ k,J k) :=
  ⟨fun z=>(⟨k,z.1⟩,⟨k,z.2⟩),fun x y h => Prod.ext
    (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst h)).2)
    (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.snd h)).2)⟩

def ActualDiagonalRectangleSupport
    {K : Type*} {I J : K→Type*}
    (X : Matrix ((Σ k,I k)×(Σ k,J k)) ((Σ k,I k)×(Σ k,J k)) ℂ) : Prop :=
  ∀ p q,X p q≠0→p.1.1=p.2.1 ∧ p.1.1=q.1.1 ∧ p.1.1=q.2.1

theorem actual_dependent_rectangle_embedding_contains_common_labels
    {K : Type*} {I J : K→Type*} (k : K) (p : (Σ k,I k)×(Σ k,J k))
    (hp : p.1.1=k) (hq : p.2.1=k) :
    p∈Set.range (actualDependentRectangleEmbedding I J k) := by
  rcases p with ⟨⟨i,x⟩,⟨j,y⟩⟩
  change i=k at hp
  change j=k at hq
  subst i
  subst j
  exact ⟨(x,y),rfl⟩

theorem actual_dependent_rectangle_mulVec_restricted
    {K : Type*} [Fintype K] {I J : K→Type*}
    [∀ i,Fintype (I i)] [∀ i,Fintype (J i)]
    (X : Matrix ((Σ k,I k)×(Σ k,J k)) ((Σ k,I k)×(Σ k,J k)) ℂ)
    (hX : ActualDiagonalRectangleSupport X)
    (k : K) (w : ((Σ k,I k)×(Σ k,J k))→ℂ) (u : I k×J k) :
    let E := actualDependentRectangleEmbedding I J k
    (X*ᵥw) (E u)=(X.submatrix E E*ᵥ(w ∘ E)) u := by
  classical
  intro E
  let F (p : (Σ k,I k)×(Σ k,J k)) := X (E u) p*w p
  change ∑ p,F p = ∑ v,F (E v)
  rw [←Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ pn
  have zero : X (E u) p=0 := by
    by_contra! h
    obtain ⟨_,a,b⟩ := hX _ _ h
    have H := actual_dependent_rectangle_embedding_contains_common_labels k p a.symm b.symm
    obtain ⟨v,hv⟩ := H
    exact pn (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,hv⟩)
  change X (E u) p*w p=0
  rw [zero,zero_mul]

theorem actual_dependent_rectangle_mulVec_off_diagonal
    {K : Type*} [Fintype K] {I J : K→Type*}
    [∀ i,Fintype (I i)] [∀ i,Fintype (J i)]
    (X : Matrix ((Σ k,I k)×(Σ k,J k)) ((Σ k,I k)×(Σ k,J k)) ℂ)
    (hX : ActualDiagonalRectangleSupport X) (w : ((Σ k,I k)×(Σ k,J k))→ℂ)
    (p : (Σ k,I k)×(Σ k,J k)) (h : p.1.1≠p.2.1) :
    (X*ᵥw) p=0 := by
  classical
  apply Finset.sum_eq_zero
  intro q _
  have e : X p q=0 := not_not.mp (fun N=>h (hX p q N).1)
  change X p q*w q=0
  rw [e,zero_mul]

/-- Converse for heterogeneous local rectangles: a nonzero product
in a diagonal-rectangle range would give a nonzero product in one
actual constituent range. The surviving diagonal label is derived
from the matrix, not supplied. -/
theorem actual_dependent_rectangle_total_is_product_free
    {K : Type*} [Fintype K] {I J : K→Type*}
    [∀ i,Fintype (I i)] [∀ i,Fintype (J i)]
    (X : Matrix ((Σ k,I k)×(Σ k,J k)) ((Σ k,I k)×(Σ k,J k)) ℂ)
    (hX : ActualDiagonalRectangleSupport X)
    (free : ∀ (k : K) (a : I k→ℂ) (b : J k→ℂ),(fun p : I k×J k=>a p.1*b p.2)≠0 →
      let E := actualDependentRectangleEmbedding I J k
      (fun p : I k×J k=>a p.1*b p.2)∉LinearMap.range (X.submatrix E E).mulVecLin)
    (a : (Σ k,I k)→ℂ) (b : (Σ k,J k)→ℂ)
    (hn : (fun p : (Σ k,I k)×(Σ k,J k)=>a p.1*b p.2)≠0) :
    (fun p : (Σ k,I k)×(Σ k,J k)=>a p.1*b p.2)∉LinearMap.range X.mulVecLin := by
  classical
  rintro ⟨w,hw⟩
  obtain ⟨p,hp⟩ : ∃ p : (Σ k,I k)×(Σ k,J k),a p.1*b p.2≠0 := by
    by_contra! H
    exact hn (funext H)
  have same : p.1.1=p.2.1 := by
    by_contra h
    exact hp ((congrFun hw p).symm.trans (actual_dependent_rectangle_mulVec_off_diagonal X hX w p h))
  obtain ⟨u,hu⟩ := actual_dependent_rectangle_embedding_contains_common_labels p.1.1 p rfl same.symm
  let E := actualDependentRectangleEmbedding I J p.1.1
  apply free p.1.1 (fun i=>a ⟨p.1.1,i⟩) (fun j=>b ⟨p.1.1,j⟩)
  · intro h
    apply hp
    rw [←hu]
    exact congrFun h u
  · refine ⟨w ∘ E,?_⟩
    funext z
    exact (actual_dependent_rectangle_mulVec_restricted X hX p.1.1 w z).symm.trans (congrFun hw (E z))

theorem actual_dependent_rectangle_product_has_unique_local_label
    {K : Type*} [Fintype K] {I J : K→Type*}
    [∀ i,Fintype (I i)] [∀ i,Fintype (J i)]
    (X : Matrix ((Σ k,I k)×(Σ k,J k)) ((Σ k,I k)×(Σ k,J k)) ℂ)
    (hX : ActualDiagonalRectangleSupport X)
    (a : (Σ k,I k)→ℂ) (b : (Σ k,J k)→ℂ)
    (hn : (fun p : (Σ k,I k)×(Σ k,J k)=>a p.1*b p.2)≠0)
    (hr : (fun p : (Σ k,I k)×(Σ k,J k)=>a p.1*b p.2)∈LinearMap.range X.mulVecLin) :
    ∃! k : K,(∀ x : Σ k,I k,x.1≠k→a x=0) ∧ (∀ y : Σ k,J k,y.1≠k→b y=0) := by
  classical
  obtain ⟨w,hw⟩ := hr
  have off (p : (Σ k,I k)×(Σ k,J k)) (h : p.1.1≠p.2.1) : a p.1*b p.2=0 :=
    (congrFun hw p).symm.trans (actual_dependent_rectangle_mulVec_off_diagonal X hX w p h)
  obtain ⟨p,hp⟩ : ∃ p : (Σ k,I k)×(Σ k,J k),a p.1*b p.2≠0 := by
    by_contra! H
    exact hn (funext H)
  have same : p.1.1=p.2.1 := by
    by_contra h
    exact hp (off p h)
  have a0 : a p.1≠0 := fun h=>hp (by rw [h,zero_mul])
  have b0 : b p.2≠0 := fun h=>hp (by rw [h,mul_zero])
  refine ⟨p.1.1,⟨?_,?_⟩,?_⟩
  · intro x nx
    exact (mul_eq_zero.mp (off (x,p.2) (nx ∘ fun h=> h.trans same.symm))).resolve_right b0
  · intro y ny
    exact (mul_eq_zero.mp (off (p.1,y) (Ne.symm ny))).resolve_left a0
  · intro k hk
    by_contra ne
    exact a0 (hk.1 p.1 (Ne.symm ne))

#print axioms actual_dependent_rectangle_product_has_unique_local_label
#print axioms actual_dependent_rectangle_mulVec_restricted
#print axioms actual_dependent_rectangle_mulVec_off_diagonal
#print axioms actual_dependent_rectangle_total_is_product_free
end PPTRank
