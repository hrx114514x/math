import Suite.PPTActivationEncodingNaimarkInvolution
namespace PPTActivationEncoding
open PPTActivationEffects PPTActivationFiniteGame
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]

abbrev DilatedSpace (A O : Type) := A⊕(O×A)

def naimarkStack (E : O→Matrix A A ℂ) (h : POVM E) : Matrix (O×A) A ℂ :=
  Matrix.of fun i a=>(h.1 i.1).sqrt i.2 a

theorem naimarkStack_isometry (E : O→Matrix A A ℂ) (h : POVM E) :
    (naimarkStack E h)ᴴ*naimarkStack E h=1 := by
  ext a b
  simp only [naimarkStack,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Fintype.sum_prod_type]
  rw [←h.2,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro o _
  have s := (h.1 o).sqrt_mul_self
  have e := congrFun (congrFun s a) b
  rw [← e]
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  have he := congrFun (congrFun ((h.1 o).posSemidef_sqrt.1.eq) a) j
  exact congrArg (fun z=>z*(h.1 o).sqrt j b) he

def selectorProjector {D : Type} [DecidableEq D] (label : D→O) (o : O) : Matrix D D ℂ :=
  Matrix.diagonal fun i=>if label i=o then 1 else 0

theorem selectorProjector_orthogonal {D : Type} [Fintype D] [DecidableEq D]
    (label : D→O) (o : O) : OrthogonalProjection (selectorProjector label o) := by
  constructor
  · change (selectorProjector label o)ᴴ=selectorProjector label o
    rw [selectorProjector,Matrix.diagonal_conjTranspose]
    apply congrArg Matrix.diagonal
    funext i
    by_cases h : label i=o <;> simp [Pi.star_apply,h]
  · unfold selectorProjector
    rw [Matrix.diagonal_mul_diagonal]
    have eq : (fun i : D => (if label i=o then (1:ℂ) else 0)*(if label i=o then 1 else 0)) =
        (fun i : D=>if label i=o then (1:ℂ) else 0) := by
      funext i
      by_cases e : label i=o <;> simp [e]
    rw [eq]

theorem selectorProjector_commute {D : Type} [Fintype D] [DecidableEq D]
    (label : D→O) (o p : O) : Commute (selectorProjector label o) (selectorProjector label p) := by
  change _*_=_*_
  simp only [selectorProjector,Matrix.diagonal_mul_diagonal,mul_comm]

theorem selectorProjector_sum {D : Type} [DecidableEq D] (label : D→O) :
    ∑ o,selectorProjector label o = 1 := by
  ext i j
  by_cases e : i=j
  · subst j; simp [selectorProjector,Matrix.sum_apply]
  · simp [selectorProjector,Matrix.sum_apply,Matrix.one_apply,Matrix.diagonal_apply,e]

theorem naimarkStack_selector_compression (E : O→Matrix A A ℂ) (h : POVM E) (o : O) :
    (naimarkStack E h)ᴴ*selectorProjector (Prod.fst : O×A→O) o*naimarkStack E h=E o := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [naimarkStack,selectorProjector,
    Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.of_apply,Fintype.sum_prod_type]
  have e := congrFun (congrFun (h.1 o).sqrt_mul_self a) b
  rw [←e]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single o]
  · simp only [if_pos rfl, mul_one]
    apply Finset.sum_congr rfl
    intro j _
    have he := congrFun (congrFun ((h.1 o).posSemidef_sqrt.1.eq) a) j
    simpa only [Matrix.conjTranspose_apply,Prod.fst,if_true,mul_one] using
      congrArg (fun z=>z*(h.1 o).sqrt j b) he
  · intro i _ ineq
    simp [ineq]
  · simp

theorem selectorProjector_dilation_as_blocks (o₀ o : O) :
    selectorProjector (Sum.elim (fun _ : A=>o₀) (Prod.fst : O×A→O)) o =
      Matrix.fromBlocks (selectorProjector (fun _ : A=>o₀) o) 0 0
        (selectorProjector (Prod.fst : O×A→O) o) := by
  ext i j
  cases i <;> cases j <;> simp [selectorProjector,Matrix.diagonal_apply]

def dilatedEffect (E : O→Matrix A A ℂ) (h : POVM E) (o₀ o : O) :
    Matrix (DilatedSpace A O) (DilatedSpace A O) ℂ :=
  let V := naimarkUnitaryMatrix (naimarkStack E h)
  V*selectorProjector (Sum.elim (fun _ : A=>o₀) (Prod.fst : O×A→O)) o*V

theorem dilatedEffect_compress (E : O→Matrix A A ℂ) (h : POVM E) (o₀ o : O) :
    (dilatedEffect E h o₀ o).toBlocks₁₁=E o := by
  unfold dilatedEffect
  rw [selectorProjector_dilation_as_blocks,naimarkUnitaryMatrix_compression,
    naimarkStack_selector_compression]

theorem finite_Naimark_fixed_private_space (E : O→Matrix A A ℂ) (h : POVM E) (o₀ : O) :
    let F := dilatedEffect E h o₀
    POVM F ∧ (∀ o,OrthogonalProjection (F o)) ∧ (∀ o p,Commute (F o) (F p)) ∧
      ∀ o,(F o).toBlocks₁₁=E o := by
  let V := naimarkUnitaryMatrix (naimarkStack E h)
  let S := selectorProjector (Sum.elim (fun _ : A=>o₀) (Prod.fst : O×A→O))
  let F := dilatedEffect E h o₀
  have vh : Vᴴ=V := (naimarkUnitaryMatrix_hermitian _).eq
  have vv : V*V=1 := naimarkUnitaryMatrix_sq _ (naimarkStack_isometry _ _)
  have combine (o p : O) : F o*F p=V*(S o*S p)*V := by
    change (V*S o*V)*(V*S p*V)=_
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc V V (S p*V),vv,Matrix.one_mul]
  have fpr (o : O) : OrthogonalProjection (F o) := by
    refine ⟨?_,?_⟩
    · change (V*S o*V)ᴴ=V*S o*V
      have sh : (S o)ᴴ=S o := (selectorProjector_orthogonal _ o).1.eq
      simp only [Matrix.conjTranspose_mul,vh,sh,Matrix.mul_assoc]
    · rw [combine,(selectorProjector_orthogonal _ o).2]
      rfl
  refine ⟨⟨fun o=>?_,?_⟩,fpr,fun o p=>?_,dilatedEffect_compress E h o₀⟩
  · have h := Matrix.posSemidef_conjTranspose_mul_self (F o)
    rwa [(fpr o).1.eq,(fpr o).2] at h
  · change (∑ o,V*S o*V)=1
    rw [← Matrix.sum_mul,←Matrix.mul_sum,selectorProjector_sum,Matrix.mul_one,vv]
  · change F o*F p=F p*F o
    rw [combine,combine,(selectorProjector_commute _ o p).eq]

#print axioms finite_Naimark_fixed_private_space
end
end PPTActivationEncoding
