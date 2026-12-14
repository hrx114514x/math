import Suite.RankV10ActualPurePacketEffectiveCore
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2500000

theorem actual_pure_packet_lifts_core_orthonormal_product_rows
    {A B E T S ι : Type} [Fintype ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E)
    (U : Submodule ℂ A) (P : ActualPureSecondPeeling (C.comp U.subtype))
    (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (D : T→ₗ[ℂ] P.retained→ₗ[ℂ] S) (J : S→ₗᵢ[ℂ] E)
    (core : ∀ u : U,∀ y : P.retained,J (D (f u) y)=C u y)
    (spanD : gramSpan D ⊤ ⊤=⊤)
    (w : OrthonormalBasis ι ℂ S) (l : ι→T→ₗ[ℂ] ℂ) (r : ι→P.retained→ₗ[ℂ] ℂ)
    (pure : ∀ i u y,⟪w i,D u y⟫_ℂ=l i u*r i y) :
    ∃ v : OrthonormalBasis (ι⊕P.index) ℂ (gramSpan C U ⊤),
      (∀ i (u : U) b,⟪(v (Sum.inl i):E),C u b⟫_ℂ=l i (f u)*r i (P.project b)) ∧
      (∀ j (u : U) b,⟪(v (Sum.inr j):E),C u b⟫_ℂ=P.func j u*P.coord j b) := by
  classical
  let V := gramSpan C U ⊤
  have included (u : U) (b : B) : C u b∈V :=
    Submodule.subset_span ⟨u,u.property,b,Submodule.mem_top,rfl⟩
  have Jmem (t : S) : J t∈V := by
    have HM : gramSpan D ⊤ ⊤≤V.comap J.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,_,y,_,rfl⟩
      obtain ⟨u,rfl⟩ := hf x
      change J (D (f u) y)∈V
      rw [core]
      exact included u y
    apply HM
    rw [spanD]
    trivial
  have peelMem (j : P.index) : P.gram j∈V := by
    have H := Module.Dual.range_eq_top_of_ne_zero (P.func_ne_zero j)
    obtain ⟨u,hu⟩ : (1:ℂ) ∈ LinearMap.range (P.func j) := by rw [H]; trivial
    have h := included u (P.column j)
    change (C.comp U.subtype) u (P.column j)∈V at h
    simpa only [P.actual_pure,hu,one_smul] using h
  let v0 : (ι⊕P.index)→V :=
    Sum.elim (fun i=>⟨J (w i),Jmem (w i)⟩) (fun j=>⟨P.gram j,peelMem j⟩)
  have cross (j : P.index) (t : S) : ⟪P.gram j,J t⟫_ℂ=0 := by
    let L : S→ₗ[ℂ]ℂ := (innerSL ℂ (P.gram j)).toLinearMap.comp J.toLinearMap
    have H : gramSpan D ⊤ ⊤≤LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,_,y,_,rfl⟩
      obtain ⟨u,rfl⟩ := hf x
      change ⟪P.gram j,J (D (f u) y)⟫_ℂ=0
      rw [core]
      exact P.retained_orthogonal j u y
    exact H (spanD.symm ▸ Submodule.mem_top)
  have hv : Orthonormal ℂ v0 := by
    rw [orthonormal_iff_ite]
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j => simpa [v0,Submodule.coe_inner,J.inner_map_map] using
          (orthonormal_iff_ite.mp w.orthonormal i j)
      | inr j =>
        change ⟪J (w i),P.gram j⟫_ℂ=0
        rw [←inner_conj_symm (𝕜:=ℂ),cross,map_zero]
    | inr i =>
      cases y with
      | inl j => exact cross i (w j)
      | inr j =>
        by_cases h : i=j
        · subst j
          simpa [v0,Submodule.coe_inner,inner_self_eq_norm_sq_to_K,P.unit_gram]
        · simpa [v0,Submodule.coe_inner,h] using P.gram_orthogonal i j h
  have coeff (u : U) (b : B) :
      C u b= (∑ i,(l i (f u)*r i (P.project b)) • J (w i))+
        ∑ j,(P.func j u*P.coord j b) • P.gram j := by
    have H := congrArg J (w.sum_repr' (D (f u) (P.project b)))
    rw [core] at H
    have hU := P.actual_expansion u b
    change C u b=C u (P.project b)+∑ j,P.coord j b • ((C.comp U.subtype) u (P.column j)) at hU
    rw [hU,←H]
    simp only [map_sum,map_smul,pure,P.actual_pure,smul_smul,mul_comm]
  have hspan : Submodule.span ℂ (Set.range v0)=⊤ := by
    let T0 := Submodule.span ℂ (Set.range v0)
    have L : V≤T0.map V.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,b,_,rfl⟩
      have H := coeff ⟨a,ha⟩ b
      rw [H]
      apply Submodule.add_mem
      · apply Submodule.sum_mem
        intro i _
        apply Submodule.smul_mem
        exact ⟨v0 (Sum.inl i),Submodule.subset_span (Set.mem_range_self _),rfl⟩
      · apply Submodule.sum_mem
        intro j _
        apply Submodule.smul_mem
        exact ⟨v0 (Sum.inr j),Submodule.subset_span (Set.mem_range_self _),rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y,hy,hxy⟩ := L x.property
    have := Subtype.ext hxy
    simpa [←this] using hy
  let v := OrthonormalBasis.mk hv hspan.ge
  have ve (x : ι⊕P.index) : v x=v0 x := congrFun (OrthonormalBasis.coe_mk hv hspan.ge) x
  refine ⟨v,?_,?_⟩
  · intro i u b
    rw [ve]
    change ⟪J (w i),C u b⟫_ℂ=_
    have H := P.actual_expansion u b
    change C u b=C u (P.project b)+∑ j,P.coord j b • ((C.comp U.subtype) u (P.column j)) at H
    rw [H,←core,inner_add_right,J.inner_map_map,pure,inner_sum]
    simp only [P.actual_pure,inner_smul_right]
    have zero (j : P.index) : ⟪J (w i),P.gram j⟫_ℂ=0 := by
      rw [←inner_conj_symm (𝕜:=ℂ),cross,map_zero]
    simp [zero]
  · intro j u b
    rw [ve]
    change ⟪P.gram j,C u b⟫_ℂ=_
    have H := P.actual_expansion u b
    change C u b=C u (P.project b)+∑ k,P.coord k b • ((C.comp U.subtype) u (P.column k)) at H
    have zero : ⟪P.gram j,C u (P.project b)⟫_ℂ=0 := P.retained_orthogonal j u (P.project b)
    rw [H,inner_add_right,inner_sum,zero,zero_add]
    simp only [P.actual_pure,inner_smul_right]
    have gram (k : P.index) : ⟪P.gram j,P.gram k⟫_ℂ = if k=j then 1 else 0 := by
      by_cases z : k=j
      · subst k
        simp [inner_self_eq_norm_sq_to_K,P.unit_gram]
      · simp [z,P.gram_orthogonal _ _ (Ne.symm z)]
    simp [gram,mul_comm,mul_left_comm,mul_assoc]

#print axioms actual_pure_packet_lifts_core_orthonormal_product_rows
end PPTRank
