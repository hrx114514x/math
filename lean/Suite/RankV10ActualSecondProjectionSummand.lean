import Suite.RankV10RetainedOldCoreProjection

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
set_option maxHeartbeats 3200000

theorem actual_second_split_is_true_gram_projection
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→B→ₗ[ℂ] E) (S : Submodule ℂ E) (Q : B→ₗ[ℂ] B)
    (inside : ∀ a b,C a (Q b)∈S)
    (outside : ∀ a b,C a (b-Q b)∈Sᗮ) :
    ∀ a b,S.orthogonalProjectionFn (C a b)=C a (Q b) := by
  intro a b
  have E : C a b=C a (Q b)+C a (b-Q b) := by rw [←map_add];congr 1;abel
  exact Submodule.eq_orthogonalProjection_of_mem_orthogonal' (inside a b) (outside a b) E

private theorem original_pair_from_actual_product_basis
    {A B E I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (a : Basis I ℂ A) (b : Basis J ℂ B)
    (u : A) (v : B) :
    (∑ p : I×J,(a.equivFun u p.1*b.equivFun v p.2) • C (a p.1) (b p.2))=C u v := by
  classical
  rw [Fintype.sum_prod_type]
  have H : C u v=C (∑ i,a.equivFun u i•a i) (∑ j,b.equivFun v j•b j) := by
    rw [a.sum_equivFun,b.sum_equivFun]
  rw [H]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (a.equivFun u i)]

/-- The same second-side projection in the two genuine Gram maps
gives a literal PPT summand. It contradicts extremality if the inner
summand is nonzero and a true nonzero second direction is lost. -/
theorem actual_fixed_inner_second_projection_excludes_extreme
    {A B E E' I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (S : Submodule ℂ E) (Sp : Submodule ℂ E') (Q : B→ₗ[ℂ] B)
    (innerC : ∀ a b,C a (Q b)∈S) (innerCp : ∀ a b,Cp a (Q b)∈Sp)
    (outerC : ∀ a b,C a (b-Q b)∈Sᗮ) (outerCp : ∀ a b,Cp a (b-Q b)∈Spᗮ)
    (hnonzero : ∃ a b,C a (Q b)≠0)
    (hlost : ∃ b,b≠0∧Q b=0)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun i : I×J=> C (a i.1) (b i.2)))
    (extreme : ∀ Y Z,Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ,0≤r ∧ Y=(r:ℂ)•X) : False := by
  classical
  have HC := actual_second_split_is_true_gram_projection (fun a=>C a) S Q innerC outerC
  have HCp := actual_second_split_is_true_gram_projection Cp Sp Q innerCp outerCp
  have projCross : CrossGram (fun i j=>S.orthogonalProjection (C (a i) (b j)))
      (fun i j=>Sp.orthogonalProjection (Cp (a i) (b j))) := by
    intro i k j l
    change ⟪Sp.orthogonalProjectionFn (Cp (a i) (b j)),Sp.orthogonalProjectionFn (Cp (a k) (b l))⟫_ℂ =
      ⟪S.orthogonalProjectionFn (C (a k) (b j)),S.orthogonalProjectionFn (C (a i) (b l))⟫_ℂ
    rw [HCp,HCp,HC,HC]
    exact g (a i) (a k) (Q (b j)) (Q (b l))
  have some : ∃ i j,S.orthogonalProjection (C (a i) (b j))≠0 := by
    by_contra! all
    obtain ⟨a₀,b₀,nonzero⟩ := hnonzero
    have hh := congrArg S.orthogonalProjection (original_pair_from_actual_product_basis C a b a₀ b₀)
    rw [map_sum] at hh
    simp only [map_smul,all,smul_zero,Finset.sum_const_zero] at hh
    have key : S.orthogonalProjectionFn (C a₀ b₀)=0 := congrArg Subtype.val hh.symm
    exact nonzero (by rwa [HC] at key)
  obtain ⟨b₀,bne,lost⟩ := hlost
  obtain ⟨a₀,ane⟩ : ∃ a : A,C a b₀≠0 := by
    by_contra! H
    exact bne (fullB b₀ H)
  let coeff (i : I×J) := a.equivFun a₀ i.1*b.equivFun b₀ i.2
  have sum_actual := original_pair_from_actual_product_basis C a b a₀ b₀
  have loss : S.orthogonalProjection (∑ i,coeff i • C (a i.1) (b i.2))=0 := by
    change S.orthogonalProjection (∑ i : I×J,(a.equivFun a₀ i.1*b.equivFun b₀ i.2) • C (a i.1) (b i.2))=0
    rw [sum_actual]
    apply Subtype.ext
    change S.orthogonalProjectionFn (C a₀ b₀)=0
    rw [HC,lost,map_zero]
  exact nonextreme_of_nonzero_retained_gram_with_lost_column
    (fun i j=>C (a i) (b j)) (fun i j=>Cp (a i) (b j))
    (fun i k j l=>g (a i) (a k) (b j) (b l))
    S Sp projCross some coeff loss (by simpa only [coeff,sum_actual] using ane) X hX extreme

end PPTRank

#print axioms PPTRank.actual_fixed_inner_second_projection_excludes_extreme
