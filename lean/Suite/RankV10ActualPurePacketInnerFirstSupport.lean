import Suite.RankV10ActualPurePacketInnerSecondShape
namespace PPTRank
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 2900000

/-- The inner component including every nonexternal pure axis has
the exact effective first support of the retained core, not just
an upper bound, and has full second support in its actual image. -/
theorem actual_pure_inner_second_has_exact_first_and_full_second
    {A B E T S : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (P : ActualPureSecondPeeling (C.comp U.subtype))
    (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (D : T→ₗ[ℂ] P.retained→ₗ[ℂ] S) (I : S→ₗᵢ[ℂ] E)
    (hD : ∀ (u : U) (b : P.retained),I (D (f u) b)=C u b)
    (hfirst : ∀ t,(∀ b,D t b=0)→t=0) (hsecond : ∀ b,(∀ t,D t b=0)→b=0) :
    let Q := LinearMap.range (actualPureInnerSecondEmbedding C U P f)
    ∃ (e : T→ₗ[ℂ] U),
      (∀ t,f (e t)=t) ∧ (∀ (u : U) (q : Q),C u q=C (e (f u)) q) ∧
      (∀ t,(∀ q : Q,C (e t) q=0)→t=0) ∧
      (∀ q : Q,(∀ u : U,C u q=0)→q=0) := by
  classical
  intro Q
  let L := {i : P.index // P.func i∈(LinearMap.ker f).dualAnnihilator}
  let J := actualPureInnerSecondEmbedding C U P f
  obtain ⟨eq,hpr,hco,hJ⟩ := actual_pure_inner_second_embedding_readout C U P f
  have hc (u : U) (hu : f u=0) (b : P.retained) : C u b=0 := by
    rw [←hD,hu,map_zero,LinearMap.zero_apply,map_zero]
  have hKer := actual_pure_inner_second_core_factor_on_kernel C U P f hc
  obtain ⟨e,he⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have he1 (t : T) : f (e t)=t := LinearMap.congr_fun he t
  refine ⟨e,he1,?_,?_,?_⟩
  · intro u q
    obtain ⟨z,hz⟩ := q.property
    have hh : f (u-e (f u))=0 := by rw [map_sub,he1,sub_self]
    have H := hKer (u-e (f u)) hh z
    change C ((u:A)-(e (f u):A)) (J z)=0 at H
    rw [map_sub,LinearMap.sub_apply,hz,sub_eq_zero] at H
    exact H
  · intro t ht
    apply hfirst
    intro b
    have H : (b:B)∈Q := ⟨(b,0),by simp [eq]⟩
    have h := ht ⟨b,H⟩
    change C (e t) b=0 at h
    rw [←hD,he1] at h
    exact I.injective (h.trans (map_zero I).symm)
  · intro q hq
    obtain ⟨z,hz⟩ := q.property
    have hSum (u : U) : C u q=C u z.1+
        ∑ i : L,(z.2 i * P.func i.1 u) • P.gram i.1 := by
      change C u (q:B)=_
      rw [←hz,eq,map_add,map_sum]
      simp only [map_smul,show ∀ i : L,C u (P.column i.1)=P.func i.1 u • P.gram i.1
        from fun i=>P.actual_pure u i.1,smul_smul]
      congr 1
    have hz2 (i : L) : z.2 i=0 := by
      obtain ⟨u,hu⟩ : ∃ u : U,P.func i.1 u≠0 := by
        apply not_forall.mp
        intro H
        exact P.func_ne_zero i.1 (LinearMap.ext H)
      have H := congrArg (fun x : E=>⟪P.gram i.1,x⟫_ℂ) (hSum u)
      have ho : ⟪P.gram i.1,C u z.1⟫_ℂ=0 := P.retained_orthogonal i.1 u z.1
      change ⟪P.gram i.1,C u q⟫_ℂ =
        ⟪P.gram i.1,C u z.1+∑ j : L,(z.2 j*P.func j.1 u) • P.gram j.1⟫_ℂ at H
      rw [hq u,inner_zero_right,inner_add_right,ho,zero_add,inner_sum] at H
      have gram (j : L) : ⟪P.gram i.1,P.gram j.1⟫_ℂ=if i=j then 1 else 0 := by
        by_cases I : i=j
        · subst j
          simp [inner_self_eq_norm_sq_to_K,P.unit_gram]
        · have ne : i.1≠j.1 := fun Z=>I (Subtype.ext Z)
          simp [I,P.gram_orthogonal _ _ ne]
      simp only [inner_smul_right,gram] at H
      rw [Finset.sum_eq_single i] at H
      · simp only [if_pos rfl,mul_one] at H
        have Hm : z.2 i*P.func i.1 u=0 := by simpa using H.symm
        exact (mul_eq_zero.mp Hm).resolve_right hu
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    have qCore (u : U) : C u z.1=0 := by
      simpa [hq u,hz2] using (hSum u).symm
    have hz1 : z.1=0 := by
      apply hsecond
      intro t
      obtain ⟨u,rfl⟩ := hf t
      exact I.injective (by rw [hD,qCore,map_zero])
    apply Subtype.ext
    rw [←hz]
    have H : z=0 := Prod.ext hz1 (funext hz2)
    rw [H,map_zero]
    rfl

#print axioms actual_pure_inner_second_has_exact_first_and_full_second
end PPTRank
