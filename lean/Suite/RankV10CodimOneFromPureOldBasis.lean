import Suite.RankV10ActualCodimOnePureGroupExtension
import Suite.RankV10ActualOldPureBasisCount

namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators
set_option maxHeartbeats 6200000

/-- Actual pure coordinates on the full second space are enough:
all normalized groups, covers, counts and orthogonal projections
are constructed rather than provided by an outside decomposition. -/
theorem actual_codim_one_from_full_pure_old_basis
    {A B E E' I : Type} [Fintype I]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (h : A) (α : A→ₗ[ℂ] U) (β : A→ₗ[ℂ] ℂ)
    (split : ∀ a,(α a:A)+β a•h=a)
    (dimU : 2≤Module.finrank ℂ U) (fullA : ∀ a,(∀ b,C a b=0)→a=0)
    (noOne : ∀ b : B,b≠0→Module.finrank ℂ (LinearMap.range (C.flip b))≠1)
    (e₀ : Basis I ℂ B) (l : I→U→ₗ[ℂ] ℂ) (v : I→E)
    (hON : Orthonormal ℂ v) (hn : ∀ i,l i≠0)
    (old₀ : ∀ (u : U) i,C u (e₀ i)=l i u•v i)
    (zeroV : zeroFiber C U=⊥)
    (dS : Module.finrank ℂ (gramSpan C U ⊤)=Module.finrank ℂ B)
    (dE : Module.finrank ℂ E=Module.finrank ℂ B+1) :
    ∃ (w : OrthonormalBasis (Fin (Module.finrank ℂ B+1)) ℂ E)
      (p : Fin (Module.finrank ℂ B+1)→A→ₗ[ℂ]ℂ)
      (q : Fin (Module.finrank ℂ B+1)→B→ₗ[ℂ]ℂ),
      ∀ i a b,⟪w i,C a b⟫_ℂ=p i a*q i b := by
  classical
  let Q : Submodule ℂ B := ⊤
  let e : Basis I ℂ Q := e₀.map Submodule.topEquiv.symm
  have old (u : U) (i : I) : C u (e i)=l i u•v i := by simpa [Q,e,Basis.map_apply] using old₀ u i
  have hQ : IsCompl Q (zeroFiber C U) := by rw [zeroV]; exact isCompl_top_bot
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
  have splitB (y : B) : ∑ j,emb j (P j y)=y := by
    have rr : R y=0 := by
      have hmem := (V.linearProjOfIsCompl Q hQ.symm y).2
      change R y∈zeroFiber C U at hmem
      rwa [zeroV,Submodule.mem_bot] at hmem
    have H := hsplit y
    rwa [rr,zero_add,eq_comm] at H
  let K (i : G) := Σ j : {j : G // j≠i}, EuclideanSpace ℂ (n j.1)
  let gen (i : G) (k : K i) : B := emb k.1.1 k.2
  have hcover (i : G) (b : B) : b-emb i (P i b) ∈ Submodule.span ℂ (Set.range (gen i)) := by
    have ef : ∑ j∈Finset.univ.erase i,emb j (P j b)=b-emb i (P i b) :=
      eq_sub_of_add_eq ((Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans (splitB b))
    rw [←ef]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.subset_span ⟨⟨⟨j,(Finset.mem_erase.mp hj).1⟩,P j b⟩,rfl⟩
  have sep (i : G) (k : K i) : ∃ u : U,i.1 u=1∧C u (gen i k)=0 := by
    have H : i.1 ∉ Submodule.span ℂ (Set.range (fun _ : Unit => k.1.1.1)) := by
      intro hin
      rw [show Set.range (fun _ : Unit => k.1.1.1)={k.1.1.1} by simp] at hin
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hin
      exact distinct i k.1.1 (Ne.symm k.1.2) ⟨c,hc.symm⟩
    obtain ⟨u,hu,hu0⟩ := normalized_external_input i.1 (fun _ : Unit => k.1.1.1) H
    refine ⟨u,hu,?_⟩
    change C u (emb k.1.1 k.2)=0
    rw [hOld,hu0 (),zero_smul]
  have spread (i : G) : ∃ j : G,i≠j := by
    by_contra! lone
    have inj : Function.Injective i.1 := by
      intro a b e
      apply sub_eq_zero.mp
      apply Subtype.ext
      apply fullA
      intro z
      have ht (j : G) : j.1 (a-b)=0 := by rw [←lone j,map_sub,e,sub_self]
      change C (a-b:U) z=0
      rw [←splitB z,map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [hOld,ht,zero_smul]
    have Hdim := LinearMap.finrank_range_of_inj inj
    have Hbound := Submodule.finrank_mono (show LinearMap.range i.1≤(⊤:Submodule ℂ ℂ) from le_top)
    rw [finrank_top,Module.finrank_self,Hdim] at Hbound
    omega
  have oldCard : Fintype.card (Σ i : G,Fin (Fintype.card (n i)))=Module.finrank ℂ B := by
    calc
      _ = Fintype.card (Σ i : G,n i) := by simp [Fintype.card_sigma]
      _ = Fintype.card I := Fintype.card_congr (Equiv.sigmaFiberEquiv tag)
      _ = Module.finrank ℂ B := (Module.finrank_eq_card_basis e₀).symm
  have newCard : Fintype.card (Option (Σ i : G,Fin (Fintype.card (n i))))=Module.finrank ℂ E := by
    simp [oldCard,dE]
  obtain ⟨w,p,q,rows⟩ := actual_codim_one_pure_groups_have_orthonormal_product_rows n K C Cp g
    U h α β split emb P hP crossP splitB J (fun i : G => i.1) (fun _=>u₀) h1 (fun i u=>hOld u i)
    gen hcover sep (by rw [dS,dE]) newCard spread noOne
  let E := Fintype.equivOfCardEq (show Fintype.card (Option (Σ i : G,Fin (Fintype.card (n i))))=
      Fintype.card (Fin (Module.finrank ℂ B+1)) by rw [newCard,Fintype.card_fin,dE])
  refine ⟨w.reindex E,fun i=>p (E.symm i),fun i=>q (E.symm i),?_⟩
  intro i
  simpa only [OrthonormalBasis.reindex_apply] using rows (E.symm i)

end PPTRank

#print axioms PPTRank.actual_codim_one_from_full_pure_old_basis
