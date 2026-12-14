import Suite.RankV10NormalEigenbasis
import Suite.RankV10CodimOneAllGroupsNormal
import Suite.RankV10ProductExpansionRank

namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators
set_option maxHeartbeats 4000000

theorem normal_matrix_has_adjoint_eigenvectors_as_ONB
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (normal : Mᴴ*M=M*Mᴴ) :
    ∃ v : OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n),
      ∀ k,∃ μ : ℂ, Matrix.toEuclideanLin Mᴴ (v k)=μ•v k := by
  let T : ℂ→ₗ[ℂ] Matrix n n ℂ := (LinearMap.id : ℂ→ₗ[ℂ] ℂ).smulRight M
  have hn (a : ℂ) : (T a)ᴴ * T a=T a*(T a)ᴴ := by
    change (a•M)ᴴ*(a•M)=(a•M)*(a•M)ᴴ
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul]
    rw [smul_smul,smul_smul,normal,mul_comm (star a) a]
  obtain ⟨v,hv⟩ := orthonormal_eigenbasis_for_normal_linear_family T hn
  refine ⟨v,?_⟩
  intro k
  simpa [T] using hv 1 k

/-- Exact product-row expansion after adding one row to the old
normalized coordinate groups. One term comes from the new scalar
residual; every other term comes from an actual old normal block. -/
theorem codim_one_normal_blocks_have_orthonormal_product_rows
    {I A B E : Type*} [Fintype I]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (n : I→Type*) [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A) (h : A)
    (α : A→ₗ[ℂ] U) (β : A→ₗ[ℂ] ℂ) (splitA : ∀ a,(α a:A)+β a•h=a)
    (emb : ∀ i,EuclideanSpace ℂ (n i) →ₗ[ℂ] B)
    (P : ∀ i,B→ₗ[ℂ] EuclideanSpace ℂ (n i))
    (splitB : ∀ b,∑ i,emb i (P i b)=b)
    (J : ∀ i,EuclideanSpace ℂ (n i) →ₗᵢ[ℂ] E) (l : I→U→ₗ[ℂ] ℂ)
    (M : ∀ i,Matrix (n i) (n i) ℂ) (normal : ∀ i,(M i)ᴴ*M i=M i*(M i)ᴴ)
    (w : E) (r : B→ₗ[ℂ] ℂ) (unit : ⟪w,w⟫_ℂ=1)
    (orthW : ∀ i x,⟪w,J i x⟫_ℂ=0)
    (orth : ∀ i k,i≠k→∀ x y,⟪J i x,J k y⟫_ℂ=0)
    (old : ∀ i (u : U) y,C u (emb i y)=l i u•J i y)
    (new : ∀ i y,C h (emb i y)=J i (Matrix.toEuclideanLin (M i) y)+r (emb i y)•w)
    (df : Fintype.card (Option (Σ i, Fin (Fintype.card (n i)))) = Module.finrank ℂ E) :
    ∃ (e : OrthonormalBasis (Option (Σ i, Fin (Fintype.card (n i)))) ℂ E)
      (p : Option (Σ i, Fin (Fintype.card (n i))) → A →ₗ[ℂ] ℂ)
      (q : Option (Σ i, Fin (Fintype.card (n i))) → B →ₗ[ℂ] ℂ),
      ∀ k a b, ⟪e k,C a b⟫_ℂ = p k a * q k b := by
  classical
  choose v hv using fun i => normal_matrix_has_adjoint_eigenvectors_as_ONB (M i) (normal i)
  choose μ hμ using hv
  let T := Option (Σ i, Fin (Fintype.card (n i)))
  let a (j : T) : E := j.elim w (fun k => J k.1 (v k.1 k.2))
  have hwrev (i : I) (y : EuclideanSpace ℂ (n i)) : ⟪J i y,w⟫_ℂ=0 := by
    rw [←inner_conj_symm,orthW,starRingEnd_apply,star_zero]
  have ha : Orthonormal ℂ a := by
    rw [orthonormal_iff_ite]
    intro x y
    rcases x with _|⟨i,k⟩ <;> rcases y with _|⟨j,s⟩
    · simpa [a] using unit
    · simp [a,orthW]
    · simp [a,hwrev]
    · by_cases e : i=j
      · subst j
        rw [show a (some ⟨i,k⟩)=J i (v i k) by rfl,show a (some ⟨i,s⟩)=J i (v i s) by rfl]
        rw [LinearIsometry.inner_map_map]
        have eq : (some (⟨i,k⟩ : Σ i, Fin (Fintype.card (n i)))=some ⟨i,s⟩) ↔ k=s := by
          simp [Sigma.mk.inj_iff]
        simpa only [eq] using orthonormal_iff_ite.mp (v i).orthonormal k s
      · have ne : (some (⟨i,k⟩ : Σ i, Fin (Fintype.card (n i)))) ≠ some ⟨j,s⟩ := by
          intro hE
          exact e (congrArg Sigma.fst (Option.some.inj hE))
        rw [if_neg ne]
        exact orth i j e _ _
  let basis : OrthonormalBasis T ℂ E :=
    OrthonormalBasis.mk ha (ha.linearIndependent.span_eq_top_of_card_eq_finrank df).ge
  have hbasis (k : T) : basis k=a k := congrFun (OrthonormalBasis.coe_mk ha _) k
  have oldC (u : U) (b : B) : C u b = ∑ i,l i u • J i (P i b) := by
    nth_rewrite 1 [←splitB b]
    simp only [map_sum,old]
  have newC (b : B) : C h b = (∑ i,J i (Matrix.toEuclideanLin (M i) (P i b)))+r b•w := by
    calc
      C h b = C h (∑ i,emb i (P i b)) := congrArg (C h) (splitB b).symm
      _ = _ := by
        rw [map_sum]
        simp_rw [new]
        rw [Finset.sum_add_distrib,←Finset.sum_smul,←map_sum,splitB]
  have ca (a : A) (b : B) : C a b =
      (∑ i,(l i (α a) • J i (P i b) + β a • J i (Matrix.toEuclideanLin (M i) (P i b))))+
        (β a*r b) • w := by
    nth_rewrite 1 [←splitA a]
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,oldC,newC,
      smul_add,smul_smul,Finset.smul_sum,←add_assoc,←Finset.sum_add_distrib]
  let L (k : T) (a : A) : ℂ :=
    k.elim (β a) (fun s => l s.1 (α a)+β a*star (μ s.1 s.2))
  let R (k : T) (b : B) : ℂ :=
    k.elim (r b) (fun s => ⟪v s.1 s.2,P s.1 b⟫_ℂ)
  have factors (k : T) (x : A) (y : B) : ⟪basis k,C x y⟫_ℂ=L k x*R k y := by
    rw [hbasis,ca]
    cases k with
    | none => simp [a, L, R, orthW, unit, inner_add_right, inner_sum, inner_smul_right]
    | some k =>
      obtain ⟨i,t⟩ := k
      have isolate :
          (∑ j, ⟪J i (v i t),
            l j (α x) • J j (P j y) + β x • J j (Matrix.toEuclideanLin (M j) (P j y))⟫_ℂ) =
          ⟪J i (v i t), l i (α x) • J i (P i y)+β x • J i (Matrix.toEuclideanLin (M i) (P i y))⟫_ℂ := by
        apply Finset.sum_eq_single i
        · intro j _ hj
          simp only [inner_add_right,inner_smul_right,orth i j hj.symm,mul_zero,zero_add]
        · simp
      simp only [a,L,R,Option.elim,inner_add_right,inner_sum,inner_smul_right,hwrev,mul_zero,add_zero]
      simp only [inner_add_right,inner_smul_right] at isolate
      rw [isolate,LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,
        external_matrix_adjoint_action_inner,hμ,inner_smul_left]
      change l i (α x)*⟪v i t,P i y⟫_ℂ + β x*(star (μ i t)*⟪v i t,P i y⟫_ℂ)
        = (l i (α x)+β x*star (μ i t))*⟪v i t,P i y⟫_ℂ
      ring
  let Lmap (k : T) : A→ₗ[ℂ] ℂ :=
    k.elim β (fun t => (l t.1).comp α + (star (μ t.1 t.2)) • β)
  let Rmap (k : T) : B→ₗ[ℂ] ℂ :=
    k.elim r (fun t => (innerSL ℂ (v t.1 t.2)).toLinearMap.comp (P t.1))
  have eqL (k : T) (w : A) : Lmap k w=L k w := by
    cases k with
    | none => rfl
    | some t =>
      change l t.1 (α w) + star (μ t.1 t.2) * β w = _
      rw [mul_comm (star (μ t.1 t.2)) (β w)]
      rfl
  have eqR (k : T) (w : B) : Rmap k w=R k w := by
    cases k <;> rfl
  refine ⟨basis,Lmap,Rmap,fun k a b => ?_⟩
  rw [eqL,eqR]
  exact factors k a b

/-- Exact product-row expansion after adding one row to the old
normalized coordinate groups. One term comes from the new scalar
residual; every other term comes from an actual old normal block. -/
theorem codim_one_normal_blocks_literal_product_expansion
    {I A B E A₀ B₀ : Type*} [Fintype I] [Fintype A₀] [Fintype B₀]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (n : I→Type*) [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A) (h : A)
    (α : A→ₗ[ℂ] U) (β : A→ₗ[ℂ] ℂ) (splitA : ∀ a,(α a:A)+β a•h=a)
    (emb : ∀ i,EuclideanSpace ℂ (n i) →ₗ[ℂ] B)
    (P : ∀ i,B→ₗ[ℂ] EuclideanSpace ℂ (n i))
    (splitB : ∀ b,∑ i,emb i (P i b)=b)
    (J : ∀ i,EuclideanSpace ℂ (n i) →ₗᵢ[ℂ] E) (l : I→U→ₗ[ℂ] ℂ)
    (M : ∀ i,Matrix (n i) (n i) ℂ) (normal : ∀ i,(M i)ᴴ*M i=M i*(M i)ᴴ)
    (w : E) (r : B→ₗ[ℂ] ℂ) (unit : ⟪w,w⟫_ℂ=1)
    (orthW : ∀ i x,⟪w,J i x⟫_ℂ=0)
    (orth : ∀ i k,i≠k→∀ x y,⟪J i x,J k y⟫_ℂ=0)
    (old : ∀ i (u : U) y,C u (emb i y)=l i u•J i y)
    (new : ∀ i y,C h (emb i y)=J i (Matrix.toEuclideanLin (M i) y)+r (emb i y)•w)
    (df : Fintype.card (Option (Σ i, Fin (Fintype.card (n i)))) = Module.finrank ℂ E)
    (sa : Basis A₀ ℂ A) (sb : Basis B₀ ℂ B) :
    ∃ (p : Option (Σ i, Fin (Fintype.card (n i))) → A₀ → ℂ)
      (q : Option (Σ i, Fin (Fintype.card (n i))) → B₀ → ℂ),
      actualGramMatrix (fun i : A₀×B₀=>C (sa i.1) (sb i.2)) =
        ∑ k,productRowGram (p k) (q k) := by
  classical
  obtain ⟨basis,L,R,factors⟩ :=
    codim_one_normal_blocks_have_orthonormal_product_rows n C U h α β splitA emb P splitB
      J l M normal w r unit orthW orth old new df
  refine ⟨fun k x=>L k (sa x),fun k y=>R k (sb y),?_⟩
  ext i j
  change ⟪C (sa i.1) (sb i.2), C (sa j.1) (sb j.2)⟫_ℂ = _
  rw [←basis.sum_inner_mul_inner,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [←inner_conj_symm (C (sa i.1) (sb i.2)) (basis k),factors,factors]
  rfl

end PPTRank

#print axioms PPTRank.codim_one_normal_blocks_literal_product_expansion
