import Suite.RankV10ArbitraryGroupedExternalCount
open scoped Matrix ComplexOrder InnerProductSpace BigOperators
namespace PPTRank
set_option maxHeartbeats 6000000
/-- An actual old pure basis on the second quotient creates all the
groups and all their projections. In particular at zero surplus there
is no remaining caller-supplied decomposition or class geometry. -/
theorem literal_extreme_old_pure_basis_first_dimension_le_surplus
    {A B E E' I₀ J₀ I : Type} [Fintype I₀] [Fintype J₀] [Fintype I]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀ => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • X)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin))
    (U : Submodule ℂ A) (Q : Submodule ℂ B) (hQ : IsCompl Q (zeroFiber C U))
    (e : Basis I ℂ Q) (l : I → U →ₗ[ℂ] ℂ) (v : I → E)
    (hON : Orthonormal ℂ v) (hn : ∀ i, l i≠0)
    (old : ∀ (u : U) i, C u (e i)=l i u • v i)
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d) :
    Module.finrank ℂ U + surplus C U ≤ d := by
  classical
  obtain ⟨u₀,w,M,hval,hw,hnorm,coeff,zero⟩ :=
    actual_old_pure_coordinates_normalized_crossed_matrices C Cp g U Q e l v hON hn old
  let V := zeroFiber C U
  let Qp := Q.linearProjOfIsCompl V hQ
  let R := V.subtype.comp (V.linearProjOfIsCompl Q hQ.symm)
  let μ (i : I) : U →ₗ[ℂ] ℂ := (l i u₀)⁻¹ • l i
  have hμ (i : I) : μ i u₀=1 := inv_mul_cancel₀ (hval i)
  let G := Set.range μ
  let tag : I → G := Set.rangeFactorization μ
  letI : Fintype G := Fintype.ofFinite G
  let n (j : G) := {i : I // tag i=j}
  letI (j : G) : Fintype (n j) := Fintype.ofFinite _
  letI (j : G) : DecidableEq (n j) := Classical.decEq _
  letI (j : G) : Nonempty (n j) := by
    obtain ⟨i,hi⟩ := j.2
    exact ⟨⟨i,Subtype.ext hi⟩⟩
  let sz (i : I) : ℂ := l i u₀
  let ez (i : I) : B := (sz i)⁻¹ • (e i : B)
  let coord (i : I) : B →ₗ[ℂ] ℂ :=
    sz i • ((LinearMap.proj i).comp (e.equivFun.toLinearMap.comp Qp))
  let P (j : G) : B →ₗ[ℂ] EuclideanSpace ℂ (n j) :=
    (WithLp.linearEquiv 2 ℂ (n j → ℂ)).symm.toLinearMap.comp (LinearMap.pi fun t : n j => coord t)
  let emb (j : G) : EuclideanSpace ℂ (n j) →ₗ[ℂ] B :=
    (∑ t : n j, (LinearMap.proj t).smulRight (ez t)).comp (WithLp.linearEquiv 2 ℂ (n j → ℂ)).toLinearMap
  have emb_eq (j : G) (x : EuclideanSpace ℂ (n j)) : emb j x=∑ t : n j, x t • ez t := by
    simp [emb,LinearMap.sum_apply,LinearMap.smulRight_apply]
  have P_eq (j : G) (y : B) (t : n j) : P j y t=coord t y := rfl
  have c_e (i k : I) : coord i (ez k)=if i=k then 1 else 0 := by
    have hs : Qp (e k : B)=e k := Submodule.linearProjOfIsCompl_apply_left hQ (e k)
    change sz i * (e.equivFun (Qp ((sz k)⁻¹ • (e k:B)))) i=_
    rw [map_smul,hs,map_smul]
    have he : (e.equivFun (e k)) i=if i=k then 1 else 0 := by
      simp [Basis.equivFun_apply,Basis.repr_self,Finsupp.single_apply,eq_comm]
    simp only [Pi.smul_apply,smul_eq_mul,he]
    split_ifs with h
    · subst k
      simp [hval i,sz]
    · simp
  have c_emb (i : I) (j : G) (x : EuclideanSpace ℂ (n j)) :
      coord i (emb j x)=if h : tag i = j then x ⟨i,h⟩ else 0 := by
    rw [emb_eq,map_sum]
    simp only [map_smul,smul_eq_mul,c_e]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i,h⟩ : n j)]
      · simp
      · intro k _ hki
        have hn : i ≠ k.1 := fun h => hki (Subtype.ext h.symm)
        simp [hn]
      · simp
    · apply Finset.sum_eq_zero
      intro k _
      have hn : i ≠ k.1 := fun h' => h (h' ▸ k.2)
      simp [hn]
  have hP (j : G) (x : EuclideanSpace ℂ (n j)) : P j (emb j x)=x := by
    ext t
    change P j (emb j x) t=x t
    rw [P_eq,c_emb,dif_pos t.2]
  have crossP (j k : G) (hjk : j≠k) (x : EuclideanSpace ℂ (n k)) : P j (emb k x)=0 := by
    ext t
    change P j (emb k x) t=0
    rw [P_eq,c_emb,dif_neg (t.2.trans_ne hjk)]
  have o_e (u : U) (i : I) : C u (ez i)=μ i u • v i := by
    change C u ((sz i)⁻¹ • (e i:B))=_
    rw [map_smul,old,smul_smul]
    rfl
  let J (j : G) : EuclideanSpace ℂ (n j) →ₗᵢ[ℂ] E :=
    { (C u₀).comp (emb j) with
      norm_map' := fun x => by
        change ‖C u₀ (emb j x)‖=‖x‖
        rw [emb_eq,map_sum]
        simp_rw [map_smul,o_e,hμ,one_smul]
        have hnE := squared_norm_orthogonal_finite_sum (fun t : n j => v t.1)
          (fun s t hst => hON.inner_eq_zero (fun hm => hst (Subtype.ext hm))) (fun t => x t)
        have hh : ‖∑ t : n j, x t • v t.1‖^2=‖x‖^2 := by
          rw [hnE,PiLp.norm_sq_eq_of_L2]
          simp only [hON.norm_eq_one,one_pow,mul_one,Complex.sq_norm]
        nlinarith [norm_nonneg (∑ t : n j, x t • v t.1),norm_nonneg x] }
  have hOld (u : U) (j : G) (x : EuclideanSpace ℂ (n j)) :
      C u (emb j x)=j.1 u • J j x := by
    have hj : J j x=C u₀ (emb j x) := rfl
    rw [hj,emb_eq,map_sum,map_sum,Finset.smul_sum]
    simp_rw [map_smul,o_e,hμ,one_smul]
    apply Finset.sum_congr rfl
    intro t _
    have hh : μ t.1=j.1 := congrArg Subtype.val t.2
    rw [hh,smul_smul,smul_smul,mul_comm]
  have h1 (j : G) : j.1 u₀=1 := by
    obtain ⟨i,hi⟩ := j.2
    rw [←hi,hμ]
  have extW (j : G) : j.1 ∉ (⊥ : Submodule ℂ (U →ₗ[ℂ] ℂ)) := by
    rw [Submodule.mem_bot]
    intro h
    have hz := h1 j
    rw [h,LinearMap.zero_apply] at hz
    exact zero_ne_one hz
  have distinct (i j : G) (hij : i≠j) : ¬∃ c : ℂ, i.1=c • j.1 := by
    rintro ⟨c,hc⟩
    have hce := congrArg (fun f : U →ₗ[ℂ] ℂ => f u₀) hc
    change i.1 u₀=c*j.1 u₀ at hce
    rw [h1,h1,mul_one] at hce
    exact hij (Subtype.ext (by simpa [←hce] using hc))
  have hsplit (y : B) : y=R y + ∑ j, emb j (P j y) := by
    have hcoord : (∑ j, emb j (P j y)) = (Qp y:B) := by
      simp_rw [emb_eq,P_eq]
      rw [←Fintype.sum_sigma']
      have H := Equiv.sum_comp (Equiv.sigmaFiberEquiv tag) (fun i => coord i y • ez i)
      rw [show (∑ x : Σ j, n j, coord x.2.1 y • ez x.2.1) = _ from H]
      have hr (i : I) : coord i y • ez i=(e.repr (Qp y) i) • (e i:B) := by
        change (sz i * (e.equivFun (Qp y)) i) • ((sz i)⁻¹ • (e i:B))=_
        rw [smul_smul]
        have hh : sz i * (e.equivFun (Qp y)) i * (sz i)⁻¹=(e.repr (Qp y)) i := by
          rw [mul_comm (sz i),mul_assoc,mul_inv_cancel₀ (hval i),mul_one]
          rfl
        rw [hh]
      simp_rw [hr]
      simpa only [map_sum,map_smul] using congrArg (fun t : Q => Q.subtype t) (e.sum_repr (Qp y))
    rw [hcoord,add_comm]
    exact (Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hQ y).symm
  have H := literal_extreme_external_count_of_core_span C Cp g fullA fullB a b X hX extreme hRank U
    (⊥ : Submodule ℂ (U →ₗ[ℂ] ℂ)) (fun j : G => j.1) extW distinct n emb P hP crossP J hOld
    R hsplit (fun u _ y => mem_zeroFiber.mp (V.linearProjOfIsCompl Q hQ.symm y).2 u u.2) d dimE
  rw [finrank_bot,zero_add] at H
  omega

#print axioms literal_extreme_old_pure_basis_first_dimension_le_surplus


/-- The rank manuscript's actual zero-surplus stopping bound. -/
theorem literal_extreme_zero_surplus_old_first_dimension_le_surplus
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
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d) :
    Module.finrank ℂ U ≤ d := by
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
  have H := literal_extreme_old_pure_basis_first_dimension_le_surplus C₀ Cp g fullA fullB
    a b M hM extreme hRank U Q hQV e l v hON hl hOld' d dimE
  simpa only [hSurp,add_zero] using H

#print axioms literal_extreme_zero_surplus_old_first_dimension_le_surplus
end PPTRank
