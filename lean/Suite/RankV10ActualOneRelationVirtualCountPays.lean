import Suite.RankV10ActualOneRelationOriginalResidual
import Suite.RankV10Assemble
import Suite.RankV10OperatorQuadratic
namespace PPTRank
open scoped Matrix BigOperators InnerProductSpace
set_option maxHeartbeats 2400000

/-- Real quadratic form of the literal completed group matrices on
the full virtual coordinate space. -/
noncomputable def actualVirtualGroupsSignedNorm
    {ι : Type*} [Fintype ι] {n : ι→Type*} [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)]
    (M : ∀ i,Matrix (n i) (n i) ℂ) (x : (Σ i,n i)→ℂ) : ℝ :=
  ∑ i, (‖Matrix.toEuclideanLin (M i) ((WithLp.equiv 2 _).symm (fun j=>x ⟨i,j⟩))‖^2 -
    ‖Matrix.toEuclideanLin (M i)ᴴ ((WithLp.equiv 2 _).symm (fun j=>x ⟨i,j⟩))‖^2)

/-- Actual simultaneous contact with each nonnormal group gives a
virtual negative space of dimension equal to the genuine group count. -/
theorem actual_virtual_groups_have_full_negative_space
    {ι : Type*} [Fintype ι] {n : ι→Type*} [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)]
    (M : ∀ i,Matrix (n i) (n i) ℂ)
    (hn : ∀ i,(M i)ᴴ*M i≠M i*(M i)ᴴ) :
    ∃ N : Submodule ℂ ((Σ i,n i)→ℂ),Module.finrank ℂ N=Fintype.card ι ∧
      ∀ x∈N,x≠0→actualVirtualGroupsSignedNorm M x<0 := by
  classical
  choose v hv using (fun i => nonnormal_negative_matrix_test (M i) (hn i))
  let e (i : ι) := (WithLp.equiv 2 (n i→ℂ)).symm
  let δ (i : ι) := ‖Matrix.toEuclideanLin (M i) (e i (v i))‖^2-
    ‖Matrix.toEuclideanLin (M i)ᴴ (e i (v i))‖^2
  have hδ (i : ι) : δ i<0 := by
    change ‖Matrix.toEuclideanLin (M i) (e i (v i))‖^2 - ‖Matrix.toEuclideanLin (M i)ᴴ (e i (v i))‖^2 < 0
    rw [projected_adjoint_norm_diff_eq_commutator]
    exact hv i
  have hne (i : ι) : v i≠0 := by
    intro H
    have h := hv i
    rw [H,Matrix.mulVec_zero,star_zero,dotProduct_zero] at h
    norm_num at h
  let T : (ι→ℂ)→ₗ[ℂ]((Σ i,n i)→ℂ) :=
    { toFun := fun x p=>x p.1*v p.1 p.2
      map_add' := fun x y=>by funext p; exact add_mul _ _ _
      map_smul' := fun c x=>by funext p; exact mul_assoc _ _ _ }
  have hT : Function.Injective T := by
    intro x y H
    funext i
    have Hn : ∃ j,v i j≠0 := by
      apply not_forall.mp
      intro H0
      exact hne i (funext (fun j => H0 j))
    obtain ⟨j,hj⟩ := Hn
    exact mul_right_cancel₀ hj (congrFun H ⟨i,j⟩)
  refine ⟨LinearMap.range T,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hT,Module.finrank_fintype_fun_eq_card]
  · rintro _ ⟨x,rfl⟩ hx
    have hEq : actualVirtualGroupsSignedNorm M (T x)=∑ i,Complex.normSq (x i)*δ i := by
      unfold actualVirtualGroupsSignedNorm
      apply Finset.sum_congr rfl
      intro i _
      change ‖Matrix.toEuclideanLin (M i) (e i (x i • v i))‖^2-
        ‖Matrix.toEuclideanLin (M i)ᴴ (e i (x i • v i))‖^2=_
      change ‖Matrix.toEuclideanLin (M i) ((WithLp.linearEquiv 2 ℂ (n i→ℂ)).symm (x i • v i))‖^2-
        ‖Matrix.toEuclideanLin (M i)ᴴ ((WithLp.linearEquiv 2 ℂ (n i→ℂ)).symm (x i • v i))‖^2=_
      simp only [map_smul,norm_smul,mul_pow,Complex.sq_norm,δ,e,mul_sub]
      rfl
    obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by
      apply not_forall.mp
      intro H0
      have hX : x=0 := funext (fun j => H0 j)
      exact hx (by rw [hX,map_zero])
    have hneg : Complex.normSq (x i)*δ i<0 :=
      mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr hi) (hδ i)
    have h0 : ∑ j∈Finset.univ.erase i,Complex.normSq (x j)*δ j≤0 :=
      Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (hδ j).le)
    rw [hEq,←Finset.sum_erase_add (s:=Finset.univ) (fun j=>Complex.normSq (x j)*δ j) (Finset.mem_univ i)]
    linarith

/-- Given the verified whole-hyperplane row comparison to the
virtual completed blocks, the original rank ledger pays at least
groupCount−1. No negative subspace is taken as a hypothesis. -/
theorem actual_virtual_group_count_at_most_one_relation_loss
    {A B E E' ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullB : ∀ y,(∀ a,C a y=0)→y=0)
    (U : Submodule ℂ A) (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (n : ι→Type*) [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)]
    (I : Finset (Σ i,n i))
    (e : actualPureOneRelationSpace I→ₗ[ℂ] B) (he : Function.Injective e)
    (M : ∀ i,A→ₗ[ℂ] Matrix (n i) (n i) ℂ)
    (hit : ∀ i,∃ h,(M i h)ᴴ*M i h≠M i h*(M i h)ᴴ)
    (proj : ∀ h (w : actualPureOneRelationSpace I),
      actualVirtualGroupsSignedNorm (fun i=>M i h) w=
      ‖(gramSpan C U ⊤).orthogonalProjection (C h (e w))‖^2 -
        ‖(Submodule.span ℂ {z | ∃ u∈U,∃ b,Cp u b=z}).orthogonalProjection (Cp h (e w))‖^2) :
    Fintype.card ι+surplus C U≤d+1 := by
  classical
  obtain ⟨h,hh,hn⟩ := exists_simultaneously_nonnormal_injective C n M
    (exists_injective_ppt_slice C (fun a b=>Cp a b) g fullB) hit
  obtain ⟨N,hN,hneg⟩ := actual_virtual_groups_have_full_negative_space (fun i => M i h) hn
  have H := actual_one_relation_virtual_negative_space_pays_original_residual (ι := Σ i : ι,n i)
    C Cp g U h hh d dimE I e he (actualVirtualGroupsSignedNorm (fun i=>M i h)) N hneg (proj h)
  rwa [hN] at H

#print axioms actual_virtual_groups_have_full_negative_space
#print axioms actual_virtual_group_count_at_most_one_relation_loss
end PPTRank
