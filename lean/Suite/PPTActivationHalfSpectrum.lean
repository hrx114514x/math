import Suite.PPTActivationHalfBlocks
namespace PPTActivationHalf
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

theorem diagonal_negative_split (v : D→ℝ) :
    let s : Set D := {d | v d<0}
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (e : A⊕B ≃ D),
      ∃ X : Matrix A A ℂ, ∃ Y : Matrix B B ℂ,
      X.PosSemidef ∧ Y.PosSemidef ∧
      (Matrix.diagonal fun i => (v i:ℂ)).submatrix e e=Matrix.fromBlocks (-X) 0 0 Y := by
  classical
  intro s
  let e := Equiv.Set.sumCompl s
  let X : Matrix s s ℂ := Matrix.diagonal fun a => (-v a.val:ℝ)
  let Y : Matrix (sᶜ : Set D) (sᶜ : Set D) ℂ := Matrix.diagonal fun b => (v b.val:ℝ)
  refine ⟨↥s,↥(sᶜ : Set D), inferInstance,inferInstance,e,X,Y,?_,?_,?_⟩
  · apply Matrix.PosSemidef.diagonal
    intro a
    change (0:ℂ)≤((-v a.val:ℝ):ℂ)
    have h : v a.val<0 := a.property
    exact_mod_cast (neg_nonneg.mpr h.le)
  · apply Matrix.PosSemidef.diagonal
    intro b
    change (0:ℂ)≤(v b.val:ℂ)
    have h : ¬v b.val<0 := b.property
    exact_mod_cast (le_of_not_gt h)
  rw [Matrix.submatrix_diagonal_equiv]
  ext a b
  cases a with
  | inl a => cases b with
    | inl b =>
      by_cases h : a=b
      · subst b; simp [X,e]
      · simp [X,e,h]
    | inr b => simp [e]
  | inr a => cases b with
    | inl b => simp [e]
    | inr b =>
      by_cases h : a=b
      · subst b; simp [Y,e]
      · simp [Y,e,h]

theorem half_no_hermitian_separator
    (p : I→ℝ) (p0 : ∀ i,0≤p i) (ps : ∑ i,p i=1)
    (R : I→Matrix D D ℂ) (hR : ∀ i,PPTActivationEffects.OrthogonalProjection (R i))
    (havg : ((∑ i,(p i:ℂ)•R i)-(1/2:ℂ)•(1:Matrix D D ℂ)).PosSemidef)
    (W : Matrix D D ℂ) (hW : W.IsHermitian)
    (hs : ∀ i,(R i*W*R i).PosSemidef) :
    0≤W.trace.re := by
  classical
  let U : Matrix D D ℂ := hW.eigenvectorUnitary
  have uL : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hW.eigenvectorUnitary.property
  have uR : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hW.eigenvectorUnitary.property
  let V : Matrix D D ℂ := Matrix.diagonal fun i => (hW.eigenvalues i:ℂ)
  have spec : Uᴴ*W*U=V := hW.star_mul_self_mul_eq_diagonal
  obtain ⟨A,B,fA,fB,e,X,Y,xP,yP,diag⟩ := diagonal_negative_split hW.eigenvalues
  let S : Matrix D D ℂ → Matrix (A⊕B) (A⊕B) ℂ := fun Z => (Uᴴ*Z*U).submatrix e e
  have one : S 1=1 := by
    simp only [S, Matrix.mul_one, uL,Matrix.submatrix_one_equiv]
  have mul (Z K : Matrix D D ℂ) : S (Z*K)=S Z*S K := by
    unfold S
    rw [Matrix.submatrix_mul_equiv]
    congr 1
    simp only [Matrix.mul_assoc]
    have key : U*(Uᴴ*(K*U))=K*U := by rw [←Matrix.mul_assoc,uR,Matrix.one_mul]
    rw [key]
  have herm (Z : Matrix D D ℂ) (hZ : Z.IsHermitian) : (S Z).IsHermitian := by
    apply Matrix.IsHermitian.submatrix
    rw [show Uᴴ*Z*U=Uᴴ*Z*(Uᴴ)ᴴ by rw [Matrix.conjTranspose_conjTranspose]]
    simp only [Matrix.IsHermitian,Matrix.conjTranspose_mul,hZ.eq,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have pos (Z : Matrix D D ℂ) (hZ : Z.PosSemidef) : (S Z).PosSemidef := by
    apply Matrix.PosSemidef.submatrix
    simpa only [Matrix.conjTranspose_conjTranspose] using hZ.mul_mul_conjTranspose_same Uᴴ
  have sW : S W=Matrix.fromBlocks (-X) 0 0 Y := by simpa only [S,spec,V] using diag
  have hS i : PPTActivationEffects.OrthogonalProjection (S (R i)) :=
    ⟨herm _ (hR i).1,by rw [←mul,(hR i).2]⟩
  have avg : ((∑ i,(p i:ℂ)•S (R i))-(1/2:ℂ)•(1:Matrix (A⊕B) (A⊕B) ℂ)).PosSemidef := by
    have h := pos _ havg
    have step : S ((∑ i,(p i:ℂ)•R i)-(1/2:ℂ)•1) =
        (∑ i,(p i:ℂ)•S (R i))-(1/2:ℂ)•(1:Matrix (A⊕B) (A⊕B) ℂ) := by
      have stepOne : (Uᴴ*1*U).submatrix e e=(1:Matrix (A⊕B) (A⊕B) ℂ) := one
      simp only [S,Matrix.mul_sub, sub_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
      ext a b
      simp only [Matrix.sub_apply,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply]
      have on := congrFun (congrFun stepOne a) b
      change (Uᴴ*(1:Matrix D D ℂ)*U) (e a) (e b)=(1:Matrix (A⊕B) (A⊕B) ℂ) a b at on
      rw [on]
    rwa [step] at h
  have sc i : (S (R i)*Matrix.fromBlocks (-X) 0 0 Y*S (R i)).PosSemidef := by
    simpa only [mul,sW] using pos _ (hs i)
  have tr : (S W).trace=W.trace := by
    have tr0 : (Uᴴ*W*U).trace=W.trace := by
      rw [Matrix.trace_mul_cycle,uR,Matrix.one_mul]
    unfold S
    rw [←tr0]
    exact e.sum_comp (fun d => (Uᴴ*W*U) d d)
  rw [←tr,sW]
  exact half_actual_block_no_separator p p0 ps (fun i=>S (R i)) hS avg X Y xP yP sc

#print axioms half_no_hermitian_separator
end
end PPTActivationHalf
