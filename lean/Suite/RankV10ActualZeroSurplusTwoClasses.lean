import Suite.RankV10ActualOldPureTwoClassesFactor
open scoped Matrix ComplexOrder InnerProductSpace BigOperators
namespace PPTRank
set_option maxHeartbeats 6100000
/-- The rank manuscript's actual zero-surplus stopping bound. -/
theorem literal_extreme_two_dimensional_zero_surplus_actual_two_classes
    {A B E E' I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C₀ a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C₀ a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C₀ a b=0) → b=0)
    (U : Submodule ℂ A) (hSurp : surplus C₀ U=0)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (M : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hM : M=actualGramMatrix (fun p : I₀×J₀ => C₀ (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=M → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • M)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin))
    (hU : Module.finrank ℂ U=2) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+2) :
    ∃ (l₁ l₂ : U→ₗ[ℂ] ℂ) (T₁ T₂ : B→ₗ[ℂ] E),
      (∀ (u : U) b,C₀ u b=l₁ u • T₁ b+l₂ u • T₂ b) ∧
      (∀ b q,⟪T₁ b,T₂ q⟫_ℂ=0) ∧
      (∀ u : U,u≠0 → ¬(l₁ u=0 ∧ l₂ u=0)) ∧
      (∀ b,(T₁ b=0 ∧ T₂ b=0)↔b∈zeroFiber C₀ U) := by
  classical
  let V := zeroFiber C₀ U
  obtain ⟨Q,hQ⟩ := Submodule.exists_isCompl V
  have hQV := hQ.symm
  have hQdim : Module.finrank ℂ Q = localRankB C₀ U := by
    have H := Submodule.finrank_add_eq_of_isCompl hQ
    change Module.finrank ℂ V+Module.finrank ℂ Q=Module.finrank ℂ B at H
    change Module.finrank ℂ Q=Module.finrank ℂ B-Module.finrank ℂ V
    omega
  let P := Q.linearProjOfIsCompl V hQV
  let R := V.linearProjOfIsCompl Q hQ
  have heq (y : B) : (P y:B)+(R y:B)=y :=
    Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hQV y
  let D : U →ₗ[ℂ] Q →ₗ[ℂ] E := (LinearMap.domRestrict' Q).comp (C₀.comp U.subtype)
  let Dp (x : U) (y : Q) : E' := Cp x y
  have dg : CrossGram (fun x y => D x y) Dp := fun x z y w => g x z y w
  have hfull (y : Q) (hy : ∀ x, D x y=0) : y=0 := by
    have hyV : (y:B) ∈ V := mem_zeroFiber.mpr fun x hx => hy ⟨x,hx⟩
    exact Subtype.ext (Submodule.disjoint_def.mp hQV.disjoint _ y.2 hyV)
  have hImage : gramSpan D ⊤ ⊤=gramSpan C₀ U ⊤ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,_,y,_,rfl⟩
      exact Submodule.subset_span ⟨x,x.2,y,Submodule.mem_top,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,_,rfl⟩
      have hz : C₀ x (R y)=0 := mem_zeroFiber.mp (R y).2 x hx
      rw [←heq y,map_add,hz,add_zero]
      exact Submodule.subset_span ⟨⟨x,hx⟩,Submodule.mem_top,P y,Submodule.mem_top,rfl⟩
  have hDim : Module.finrank ℂ (gramSpan D ⊤ ⊤)=Module.finrank ℂ Q := by
    rw [hImage,hQdim]
    have hl := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram C₀ _ g) U
    unfold surplus at hSurp
    omega
  obtain ⟨e,v,l,hON,hl,hOld⟩ :=
    full_second_rank_equality_has_actual_orthonormal_product_basis D Dp dg hfull hDim
  let n := Module.finrank ℂ Q
  have hOld' (u : U) (j : Fin n) : C₀ u (e j)=l j u • v j := hOld j u
  exact literal_extreme_old_pure_basis_two_classes_actual_factorization C₀ Cp g fullA fullB
    a b M hM extreme hRank U Q hQV e l v hON hl hOld' hU dimE
#print axioms literal_extreme_two_dimensional_zero_surplus_actual_two_classes
end PPTRank
