import Suite.RankV10ProductFreeInnerMixedProjection
import Suite.RankV10RetainedOldCoreProjection
open scoped Matrix InnerProductSpace ComplexOrder BigOperators BigOperators
namespace PPTRank
set_option maxHeartbeats 1400000
theorem product_free_old_core_with_pure_and_null_columns_retained_ppt_split
    {A B E E' I J I₀ J₀ L : Type} [Fintype I] [Fintype J] [Fintype I₀] [Fintype J₀]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (U H : Submodule ℂ A) (hComp : IsCompl U H)
    (Q : Submodule ℂ B) (q : B→ₗ[ℂ] Q) (hq : ∀ b : Q,q b=b)
    (ν : B→B)
    (e : Basis I ℂ U) (f : Basis J ℂ Q)
    [Fintype L]
    (p : L → B) (c : L→B→ℂ)
    (split : ∀ b : B,b=(q b:B)+ν b+∑ k,c k b • p k)
    (null : ∀ (u : U) (b : B),C u (ν b)=0)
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
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) :
    let S := Submodule.span ℂ (Set.range (fun p : I×J => C (e p.1) (f p.2)))
    let Sp := Submodule.span ℂ (Set.range (fun p : I×J => Cp (e p.1) (f p.2)))
    (∀ (h : H) (q : Q), S.orthogonalProjectionFn (C h q)=0 ∧
      Sp.orthogonalProjectionFn (Cp h q)=0) →
    let P := U.subtype.comp (U.linearProjOfIsCompl H hComp)
    let Bq := Q.subtype.comp q
    let X := actualGramMatrix (fun p : I₀×J₀ => C (a p.1) (b p.2))
    let Y := actualGramMatrix (fun p : I₀×J₀ => C (P (a p.1)) (Bq (b p.2)))
    let Z := actualGramMatrix (fun p : I₀×J₀ =>
      C (a p.1) (b p.2) - C (P (a p.1)) (Bq (b p.2)))
    (∀ x z, S.orthogonalProjectionFn (C x z)=C (P x) (Bq z) ∧
      Sp.orthogonalProjectionFn (Cp x z)=Cp (P x) (Bq z)) ∧
    Y+Z=X ∧ Y.PosSemidef ∧ (partialFirst Y).PosSemidef ∧
      Z.PosSemidef ∧ (partialFirst Z).PosSemidef := by
  classical
  let S := Submodule.span ℂ (Set.range (fun p : I×J => C (e p.1) (f p.2)))
  let Sp := Submodule.span ℂ (Set.range (fun p : I×J => Cp (e p.1) (f p.2)))
  let SP : E →ₗ[ℂ] E := S.subtype.comp S.orthogonalProjection.toLinearMap
  let SPp : E' →ₗ[ℂ] E' := Sp.subtype.comp Sp.orthogonalProjection.toLinearMap
  dsimp only
  intro rigid
  change ∀ (h : H) (u : Q), SP (C h u)=0 ∧ SPp (Cp h u)=0 at rigid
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
  have hNull (x : A) (b : B) : SP (C x (ν b))=0 ∧ SPp (Cp x (ν b))=0 := by
    have hS : C x (ν b)∈Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨⟨i,j⟩,rfl⟩
        exact (orthog_of_product_zero g (null (e i) b) x (f j)).1
      · simp
      · intro z y _ _ hz hy; simp [inner_add_left,hz,hy]
      · intro s z _ hz; simp [inner_smul_left,hz]
    have hSp : Cp x (ν b)∈Spᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨⟨i,j⟩,rfl⟩
        exact (orthog_of_product_zero g (null (e i) b) x (f j)).2
      · simp
      · intro z y _ _ hz hy; simp [inner_add_left,hz,hy]
      · intro s z _ hz; simp [inner_smul_left,hz]
    exact ⟨congrArg Subtype.val (Submodule.orthogonalProjection_eq_zero_iff.mpr hS),
      congrArg Subtype.val (Submodule.orthogonalProjection_eq_zero_iff.mpr hSp)⟩
  have hPure (x : A) (b : B) :
      SP (C x (∑ k,c k b • p k))=0 ∧ SPp (Cp x (∑ k,c k b • p k))=0 := by
    constructor
    · simp only [map_sum,map_smul]
      exact Finset.sum_eq_zero (fun k _ => by rw [(ht x k).1,smul_zero])
    · simp only [map_sum,map_smul]
      exact Finset.sum_eq_zero (fun k _ => by rw [(ht x k).2,smul_zero])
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
  let Bq := Q.subtype.comp q
  have pf (x : A) (z : B) : SP (C x z)=C (P x) (Bq z) ∧ SPp (Cp x z)=Cp (P x) (Bq z) := by
    let u := U.linearProjOfIsCompl H hComp x
    let h := H.linearProjOfIsCompl U hComp.symm x
    have hx : (u:A)+(h:A)=x := Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hComp x
    have hu : SP (C u (q z))=C u (q z) := Submodule.orthogonalProjection_eq_self_iff.mpr (hOld u (q z)).1
    have hup : SPp (Cp u (q z))=Cp u (q z) := Submodule.orthogonalProjection_eq_self_iff.mpr (hOld u (q z)).2
    change SP (C x z)=C u (q z) ∧ SPp (Cp x z)=Cp u (q z)
    constructor
    · calc
        SP (C x z)=SP (C x (q z)) := by
          nth_rewrite 1 [split z]
          rw [map_add,map_add,map_add,map_add,(hNull x z).1,(hPure x z).1,add_zero,add_zero]
        _ = C u (q z) := by rw [←hx,map_add,LinearMap.add_apply,map_add,hu,(rigid h (q z)).1,add_zero]
    · calc
        SPp (Cp x z)=SPp (Cp x (q z)) := by
          nth_rewrite 1 [split z]
          rw [map_add,map_add,map_add,map_add,(hNull x z).2,(hPure x z).2,add_zero,add_zero]
        _ = Cp u (q z) := by rw [←hx,padd,map_add,hup,(rigid h (q z)).2,add_zero]
  refine ⟨pf,?_⟩
  have retained : CrossGram
      (fun i j => S.orthogonalProjection (C (a i) (b j)))
      (fun i j => Sp.orthogonalProjection (Cp (a i) (b j))) := by
    intro i k j l
    change ⟪SPp (Cp (a i) (b j)),
      SPp (Cp (a k) (b l))⟫_ℂ =
      ⟪SP (C (a k) (b j)),
      SP (C (a i) (b l))⟫_ℂ
    rw [(pf (a i) (b j)).2,(pf (a k) (b l)).2,(pf (a k) (b j)).1,(pf (a i) (b l)).1]
    exact g _ _ _ _
  have h := crossed_projected_gram_gives_literal_ppt_decomposition
      (fun i j => C (a i) (b j)) (fun i j => Cp (a i) (b j))
      (fun i k j l => g (a i) (a k) (b j) (b l)) S Sp retained
  have G : actualGramMatrix (fun p : I₀×J₀ => S.orthogonalProjection (C (a p.1) (b p.2))) =
      actualGramMatrix (fun p : I₀×J₀ => C (P (a p.1)) (Bq (b p.2))) := by
    ext i j
    change ⟪SP (C (a i.1) (b i.2)),SP (C (a j.1) (b j.2))⟫_ℂ =
      ⟪C (P (a i.1)) (Bq (b i.2)), C (P (a j.1)) (Bq (b j.2))⟫_ℂ
    rw [(pf (a i.1) (b i.2)).1,(pf (a j.1) (b j.2)).1]
  simpa only [G, show ∀ x z, S.orthogonalProjectionFn (C x z)=C (P x) (Bq z)
    from fun x z => (pf x z).1] using h
#print axioms product_free_old_core_with_pure_and_null_columns_retained_ppt_split
end PPTRank
