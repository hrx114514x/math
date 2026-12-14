import Suite.RankV10ActualPurePacketInnerFirstSupport
namespace PPTRank
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 4000000

/-- Adding every actual inner pure coordinate increases its second
rank and old Gram rank by exactly the same count. -/
theorem actual_pure_inner_second_preserves_true_old_gram_surplus_one
    {A B E T : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (P : ActualPureSecondPeeling (C.comp U.subtype))
    (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (S : Submodule ℂ E) (D : T→ₗ[ℂ] P.retained→ₗ[ℂ] S)
    (hD : ∀ (u : U) (b : P.retained),(D (f u) b:E)=C u b)
    (hSpan : gramSpan D ⊤ ⊤=⊤)
    (hSrank : Module.finrank ℂ S=Module.finrank ℂ P.retained+1) :
    let Q := LinearMap.range (actualPureInnerSecondEmbedding C U P f)
    Module.finrank ℂ (gramSpan C U Q)=Module.finrank ℂ Q+1 := by
  classical
  intro Q
  let L := {i : P.index // P.func i∈(LinearMap.ker f).dualAnnihilator}
  let J := actualPureInnerSecondEmbedding C U P f
  obtain ⟨eq,hpr,hco,hJ⟩ := actual_pure_inner_second_embedding_readout C U P f
  let v (i : L) := P.gram i.1
  let V := Submodule.span ℂ (Set.range v)
  let Z := gramSpan C U Q
  have eCore (b : P.retained) : (b:B)∈Q := ⟨(b,0),by simp [eq]⟩
  have ePure (i : L) : P.column i.1∈Q := by
    refine ⟨(0,Pi.single i 1),?_⟩
    simp [eq,Pi.single_apply]
  have Hspan : S⊔V=Z := by
    apply le_antisymm
    · apply sup_le
      · have H : gramSpan D ⊤ ⊤≤Z.comap S.subtype := by
          apply Submodule.span_le.mpr
          rintro _ ⟨t,_,b,_,rfl⟩
          obtain ⟨u,rfl⟩ := hf t
          change (D (f u) b:E)∈Z
          rw [hD]
          exact Submodule.subset_span ⟨u,u.property,b,eCore b,rfl⟩
        intro z hz
        have h : (⟨z,hz⟩:S)∈gramSpan D ⊤ ⊤ := by rw [hSpan]; trivial
        exact H h
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        have H := Module.Dual.range_eq_top_of_ne_zero (P.func_ne_zero i.1)
        obtain ⟨u,hu⟩ : (1:ℂ)∈LinearMap.range (P.func i.1) := by rw [H]; trivial
        have h : C u (P.column i.1)∈Z :=
          Submodule.subset_span ⟨u,u.property,P.column i.1,ePure i,rfl⟩
        change ((C.comp U.subtype) u) (P.column i.1)∈Z at h
        simpa only [P.actual_pure,hu,one_smul,v] using h
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,b,hb,rfl⟩
      let u : U := ⟨a,ha⟩
      obtain ⟨z,rfl⟩ := hb
      change C u (J z)∈_
      rw [eq,map_add,map_sum]
      apply Submodule.add_mem
      · apply (le_sup_left : S≤S⊔V)
        rw [←hD]
        exact (D (f u) z.1).property
      · apply (le_sup_right : V≤S⊔V)
        apply Submodule.sum_mem
        intro i _
        rw [map_smul,show C u (P.column i.1)=P.func i.1 u • P.gram i.1 from P.actual_pure u i.1]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_range_self (f := v) i)))
  have hOrth : V≤Sᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    let H := (innerSL ℂ (v i)).toLinearMap.comp S.subtype
    have Hk : gramSpan D ⊤ ⊤≤LinearMap.ker H := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,_,b,_,rfl⟩
      obtain ⟨u,rfl⟩ := hf t
      change ⟪v i,(D (f u) b:E)⟫_ℂ=0
      rw [hD]
      exact P.retained_orthogonal i.1 u b
    have hh := Hk (show (⟨z,hz⟩:S)∈gramSpan D ⊤ ⊤ by rw [hSpan]; trivial)
    have hz' : ⟪v i,z⟫_ℂ=0 := hh
    rw [←inner_conj_symm (𝕜:=ℂ),hz',map_zero]
  have hVrank : Module.finrank ℂ V=Fintype.card L := by
    apply finrank_span_eq_card
    apply Orthonormal.linearIndependent (𝕜:=ℂ)
    rw [orthonormal_iff_ite]
    intro i j
    by_cases ne : i=j
    · subst j
      simp [v,inner_self_eq_norm_sq_to_K,P.unit_gram]
    · have hn : i.1≠j.1 := fun h=>ne (Subtype.ext h)
      simp [v,ne,P.gram_orthogonal _ _ hn]
  have hdis : Disjoint S V := S.orthogonal_disjoint.mono_right hOrth
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S V
  rw [Hspan,hdis.eq_bot,finrank_bot,add_zero,hSrank,hVrank] at hdim
  have hq : Module.finrank ℂ Q=Module.finrank ℂ P.retained+Fintype.card L := by
    change Module.finrank ℂ (LinearMap.range J)=_
    rw [LinearMap.finrank_range_of_inj hJ,Module.finrank_prod,Module.finrank_fintype_fun_eq_card]
  change Module.finrank ℂ Z=Module.finrank ℂ Q+1
  omega

theorem actual_pure_inner_second_is_nonzero_for_true_surplus_one
    {A B E T : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (P : ActualPureSecondPeeling (C.comp U.subtype)) (f : U→ₗ[ℂ] T)
    (S : Submodule ℂ E) (D : T→ₗ[ℂ] P.retained→ₗ[ℂ] S)
    (hSpan : gramSpan D ⊤ ⊤=⊤)
    (hSrank : Module.finrank ℂ S=Module.finrank ℂ P.retained+1) :
    let Q := LinearMap.range (actualPureInnerSecondEmbedding C U P f)
    ∃ q : Q,q≠0 := by
  classical
  intro Q
  obtain ⟨eq,_,_,_⟩ := actual_pure_inner_second_embedding_readout C U P f
  have pos : 0 < Module.finrank ℂ S := by omega
  obtain ⟨z,hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  obtain ⟨b,hb⟩ : ∃ b : P.retained,b≠0 := by
    apply not_forall.mp
    intro H
    have sub : gramSpan D ⊤ ⊤≤⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,_,b,_,rfl⟩
      rw [H b,map_zero]
      exact Submodule.zero_mem _
    have zz : z∈(⊥ : Submodule ℂ S) := sub (by rw [hSpan]; trivial)
    exact hz (by simpa only [Submodule.mem_bot] using zz)
  refine ⟨⟨(b:B),⟨(b,0),by simp [eq]⟩⟩,?_⟩
  intro H
  apply hb
  apply Subtype.ext
  exact congrArg (fun q : Q => (q:B)) H

#print axioms actual_pure_inner_second_is_nonzero_for_true_surplus_one
#print axioms actual_pure_inner_second_preserves_true_old_gram_surplus_one
end PPTRank
