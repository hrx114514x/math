import Suite.RankV10ProductFreeInnerMixedProjection
import Suite.RankV10RetainedOldCoreProjection
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 1400000
theorem product_free_old_core_with_one_sided_corrections_excludes_extreme
    {A B E E' I J I₀ J₀ L : Type} [Fintype I] [Fintype J] [Fintype I₀] [Fintype J₀]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (U H : Submodule ℂ A) (hComp : IsCompl U H) (hH : ∃ h : H, (h:A)≠0)
    (Q R : Submodule ℂ B) (hQR : IsCompl Q R)
    (e : Basis I ℂ U) (f : Basis J ℂ Q)
    (nonzeroCore : ∃ (u : U) (q : Q), C u q≠0)
    (p : L → B) (hR : R=Submodule.span ℂ (Set.range p))
    (l : L → U →ₗ[ℂ] ℂ) (hl : ∀ k, l k≠0)
    (v : L → E) (vp : L → E')
    (pure : ∀ (u : U) k, C u (p k)=l k u • v k)
    (purep : ∀ (u : U) k, Cp u (p k)=star (l k u) • vp k)
    (free : ∀ (x : I → ℂ) (y : J → ℂ),
      (fun q : I×J => x q.1*y q.2)≠0 →
      (fun q : I×J => x q.1*y q.2) ∉ LinearMap.range
        (actualGramMatrix (fun q : I×J => C (e q.1) (f q.2))).mulVecLin)
    (freep : ∀ (x : I → ℂ) (y : J → ℂ),
      (fun q : I×J => x q.1*y q.2)≠0 →
      (fun q : I×J => x q.1*y q.2) ∉ LinearMap.range
        (actualGramMatrix (fun q : I×J => Cp (e q.1) (f q.2))).mulVecLin)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀ => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0≤r ∧ Y=(r:ℂ) • X) :
    let S := Submodule.span ℂ (Set.range (fun p : I×J => C (e p.1) (f p.2)))
    let Sp := Submodule.span ℂ (Set.range (fun p : I×J => Cp (e p.1) (f p.2)))
    (∀ (h : H) (q : Q), S.orthogonalProjectionFn (C h q)=0 ∧
      Sp.orthogonalProjectionFn (Cp h q)=0) → False := by
  classical
  let S := Submodule.span ℂ (Set.range (fun p : I×J => C (e p.1) (f p.2)))
  let Sp := Submodule.span ℂ (Set.range (fun p : I×J => Cp (e p.1) (f p.2)))
  let SP : E →ₗ[ℂ] E := S.subtype.comp S.orthogonalProjection.toLinearMap
  let SPp : E' →ₗ[ℂ] E' := Sp.subtype.comp Sp.orthogonalProjection.toLinearMap
  change (∀ (h : H) (q : Q), SP (C h q)=0 ∧ SPp (Cp h q)=0) → False
  intro rigid
  have ax (k : L) : ∃ i : I, l k (e i)≠0 := by
    by_contra! H
    exact hl k (e.ext fun i => by simpa only [LinearMap.zero_apply] using H i)
  have ht (x : A) (k : L) : SP (C x (p k))=0 ∧ SPp (Cp x (p k))=0 := by
    have H := actual_product_free_core_and_pure_old_column_mixed_orthogonal
      (fun a b => C a b) (fun a b => Cp a b) g (fun i => (e i:A)) (fun j => (f j:B))
      (p k) (v k) (vp k) (fun i => l k (e i)) (ax k)
      (fun i => pure (e i) k) (fun i => purep (e i) k) free freep
    have hS : C x (p k)∈Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨⟨i,j⟩,rfl⟩
        rw [←inner_conj_symm]
        change (starRingEnd ℂ) ⟪C x (p k),C (e i) (f j)⟫_ℂ=0
        rw [((H x j).1 i).1,map_zero]
      · simp
      · intro z y _ _ hz hy; simp [inner_add_left,hz,hy]
      · intro c z _ hz; simp [inner_smul_left,hz]
    have hSp : Cp x (p k)∈Spᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨⟨i,j⟩,rfl⟩
        rw [←inner_conj_symm]
        change (starRingEnd ℂ) ⟪Cp x (p k),Cp (e i) (f j)⟫_ℂ=0
        rw [((H x j).1 i).2,map_zero]
      · simp
      · intro z y _ _ hz hy; simp [inner_add_left,hz,hy]
      · intro c z _ hz; simp [inner_smul_left,hz]
    have hp₁ := Submodule.orthogonalProjection_eq_zero_iff.mpr hS
    have hp₂ := Submodule.orthogonalProjection_eq_zero_iff.mpr hSp
    exact ⟨congrArg Subtype.val hp₁,congrArg Subtype.val hp₂⟩
  have hRz (a : A) (b : R) : SP (C a b)=0 ∧ SPp (Cp a b)=0 := by
    have hm : (b:B) ∈ Submodule.span ℂ (Set.range p) := hR ▸ b.2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨k,rfl⟩; exact ht a k
    · simp
    · intro x y _ _ hx hy; simp [map_add,hx.1,hx.2,hy.1,hy.2]
    · intro c x _ hx; simp [map_smul,hx.1,hx.2]
  obtain ⟨ps,pm⟩ := primed_sub_and_conj_smul_of_crossgram C (fun a b => Cp a b) g
  have pzero (b : B) : Cp 0 b=0 := by simpa only [sub_self] using ps 0 0 b
  have pneg (a : A) (b : B) : Cp (-a) b= -Cp a b := by simpa only [zero_sub,pzero] using ps 0 a b
  have padd (a c : A) (b : B) : Cp (a+c) b = Cp a b+Cp c b := by
    simpa only [sub_neg_eq_add,pneg] using ps a (-c) b
  have hOld (u : U) (q : Q) : C u q ∈ S ∧ Cp u q ∈ Sp := by
    have hu : (u:A)=∑ i, e.equivFun u i • (e i:A) := by
      simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using
        congrArg (fun z : U => (z:A)) (e.sum_equivFun u).symm
    have hq : (q:B)=∑ j, f.equivFun q j • (f j:B) := by
      simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using
        congrArg (fun z : Q => (z:B)) (f.sum_equivFun q).symm
    have hsum (s : I → A) (q : B) : Cp (∑ i, s i) q=∑ i, Cp (s i) q := by
      let pAdd : A →+ E' :=
        { toFun := fun x => Cp x q
          map_zero' := pzero q
          map_add' := fun a b => padd a b q }
      exact map_sum pAdd s Finset.univ
    constructor
    · rw [hu,hq]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩))
    · rw [hu,hq,hsum]
      simp only [pm,map_sum,map_smul,Finset.smul_sum]
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩))
  let P := U.subtype.comp (U.linearProjOfIsCompl H hComp)
  let Bq := Q.subtype.comp (Q.linearProjOfIsCompl R hQR)
  have pf (x : A) (z : B) : SP (C x z)=C (P x) (Bq z) ∧ SPp (Cp x z)=Cp (P x) (Bq z) := by
    let u := U.linearProjOfIsCompl H hComp x
    let h := H.linearProjOfIsCompl U hComp.symm x
    let q := Q.linearProjOfIsCompl R hQR z
    let r := R.linearProjOfIsCompl Q hQR.symm z
    have hx : (u:A)+(h:A)=x := Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hComp x
    have hz : (q:B)+(r:B)=z := Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hQR z
    have hu : SP (C u q)=C u q := Submodule.orthogonalProjection_eq_self_iff.mpr (hOld u q).1
    have hup : SPp (Cp u q)=Cp u q := Submodule.orthogonalProjection_eq_self_iff.mpr (hOld u q).2
    change SP (C x z)=C u q ∧ SPp (Cp x z)=Cp u q
    rw [←hz,map_add,map_add,map_add,map_add,(hRz x r).1,(hRz x r).2,add_zero,add_zero]
    constructor
    · rw [←hx,map_add,LinearMap.add_apply,map_add,hu,(rigid h q).1,add_zero]
    · rw [←hx,padd,map_add,hup,(rigid h q).2,add_zero]
  have core : ∃ x y, C (P x) (Bq y)≠0 := by
    obtain ⟨u,q,hn⟩ := nonzeroCore
    refine ⟨u,q,?_⟩
    change C (U.linearProjOfIsCompl H hComp u) (Q.linearProjOfIsCompl R hQR q)≠0
    rw [Submodule.linearProjOfIsCompl_apply_left,Submodule.linearProjOfIsCompl_apply_left]
    exact hn
  have extra : ∃ x, x≠0 ∧ P x=0 := by
    obtain ⟨h,h0⟩ := hH
    refine ⟨h,h0,?_⟩
    change U.subtype (U.linearProjOfIsCompl H hComp (h:A))=0
    rw [Submodule.linearProjOfIsCompl_apply_right,map_zero]
  exact original_extreme_excludes_retained_old_core_projection_factorization C (fun a b => Cp a b) g fullA
    S Sp P Bq (fun a b => (pf a b).1) (fun a b => (pf a b).2) core extra a b X hX extreme
#print axioms product_free_old_core_with_one_sided_corrections_excludes_extreme
end PPTRank
