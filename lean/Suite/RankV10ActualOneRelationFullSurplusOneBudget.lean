import Suite.RankV10ActualOneRelationNormalizedGroupsBound
import Suite.RankV10ActualOneRelationProportionalPartition
import Suite.RankV10ActualOneRelationGroupFirstCount
import Suite.RankV10ActualOneRelationGroupScaleChart
import Suite.RankV10ActualOneRelationPrimedOrthonormalRows
namespace PPTRank
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 3200000

/-- Sharp surplus-one stop from the original old rows, on the actually
realized core hyperplane. Neither arbitrary block embeddings nor their
negative eigenvalues are hypotheses. -/
theorem actual_one_relation_with_core_span_three_has_old_dimension_le_surplus
    {A B E E' ι : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (cross : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (noRows : NoMatchedProductRow (fun a b=>C a b) (fun a b=>Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0)
    (fullB : ∀ y,(∀ a,C a y=0)→y=0)
    (U : Submodule ℂ A) (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (s : surplus C U=1)
    (I : Finset ι) (F : B→ₗ[ℂ](ι→ℂ))
    (hF : LinearMap.range F=actualPureOneRelationSpace I)
    (l : ι→U→ₗ[ℂ]ℂ) (hnz : ∀ i,l i≠0)
    (core : ∀ i∈I,∀ j∈I,(∃ c:ℂ,l i=c • l j)→i=j)
    (th : 3≤Module.finrank ℂ (Submodule.span ℂ (l '' (I:Set ι))))
    (v : OrthonormalBasis ι ℂ (gramSpan C U ⊤))
    (old : ∀ i (u : U) b,⟪(v i:E),C u b⟫_ℂ=l i u*F b i) :
    Module.finrank ℂ U≤d := by
  classical
  obtain ⟨Γ,hΓ,G,rep,J,c,Jval,repG,cnz,cI,covScale,classes⟩ :=
    actual_one_relation_proportional_partition_with_core_representatives I l hnz core
  letI : Fintype Γ := hΓ
  obtain ⟨F1,hF1,ran⟩ := actual_one_relation_core_fixed_diagonal_scale_preserves_chart I F hF c cnz cI
  let L (i : ι) := (c i)⁻¹ • l i
  have Lc (i : ι) : l i=c i • L i := by simp [L,smul_smul,cnz i]
  have Lnz (i : ι) : L i≠0 := fun H=>hnz i (by rw [Lc,H,smul_zero])
  have LI (i : ι) (hi : i∈I) : L i=l i := by simp [L,cI i hi]
  have thL : 3≤Module.finrank ℂ (Submodule.span ℂ (L '' (I:Set ι))) := by
    have ee : L '' (I:Set ι)=l '' (I:Set ι) := by
      ext x
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨i,hi,(LI i hi).symm⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨i,hi,LI i hi⟩
    rwa [ee]
  have third := actual_one_relation_third_covector_exists I L thL
  have normalize (g : Γ) (i : ι) (hi : i∈G g) : L i=L (rep g) := by
    have toRep (j : ι) (hj : j∈G g) : L j=l (rep g) := by
      change (c j)⁻¹ • l j=l (rep g)
      rw [covScale g j hj,smul_smul,inv_mul_cancel₀ (cnz j),one_smul]
    exact (toRep i hi).trans (toRep (rep g) (repG g)).symm
  have cls (g : Γ) (i : ι) (hi : i∈G g) (j : ι) :
      j∈G g↔∃ a:ℂ,L i=a • L j := by
    constructor
    · intro hj
      exact ⟨1,by rw [normalize g i hi,normalize g j hj,one_smul]⟩
    · rintro ⟨a,ha⟩
      apply (classes g i hi j).mpr
      refine ⟨c i*a*(c j)⁻¹,?_⟩
      change l i=(c i*a*(c j)⁻¹) • l j
      rw [Lc i,ha]
      change c i • (a • ((c j)⁻¹ • l j))=_
      simp only [smul_smul,mul_assoc]
  have rows (i : ι) (u : U) (b : B) : ⟪(v i:E),C u b⟫_ℂ=L i u*F1 b i := by
    rw [old,hF1]
    change l i u*F b i=((c i)⁻¹*l i u)*(c i*F b i)
    field_simp [cnz i] <;> ring
  obtain ⟨P,e,hP,he,_,_⟩ := actual_one_relation_normalized_image_has_linear_section I F1 ran
  let S := gramSpan C U ⊤
  let D (u : U) (b : B) : S :=
    ⟨C u b,Submodule.subset_span ⟨u,u.property,b,Submodule.mem_top,rfl⟩⟩
  have Dg : CrossGram D (fun u : U=>fun b=>Cp u b) := by
    intro a b x y
    exact cross a b x y
  have sep : ∃ i∈I,∃ k∈I,¬∃ c:ℂ,L i=c•L k := by
    have nI : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      intro z
      rw [z,Finset.coe_empty,Set.image_empty,Submodule.span_empty,finrank_bot] at thL
      omega)
    obtain ⟨i,hi⟩ := nI
    obtain ⟨k,hk,hkn⟩ := third i i
    have ne : i≠k := fun h=>hkn (by rw [←h]; exact Submodule.subset_span (by simp))
    refine ⟨i,hi,k,hk,?_⟩
    intro e
    exact ne (core i hi k hk (by simpa [LI i hi,LI k hk] using e))
  obtain ⟨ii,hii,jj,hjj,sep⟩ := sep
  obtain ⟨vp,hvp⟩ := actual_one_relation_has_primed_orthonormal_product_rows
    D (fun u : U=>fun b=>Cp u b) Dg v L F1 rows I ran Lnz ii jj hii hjj sep
  let Sp := Submodule.span ℂ {z | ∃ u∈U,∃ b,Cp u b=z}
  have setEq : {z | ∃ (u:U) (b:B),Cp u b=z}={z | ∃ u∈U,∃ b,Cp u b=z} := by
    ext z
    constructor
    · rintro ⟨u,b,rfl⟩; exact ⟨u,u.property,b,rfl⟩
    · rintro ⟨u,hu,b,rfl⟩; exact ⟨⟨u,hu⟩,b,rfl⟩
  let vp1 : OrthonormalBasis ι ℂ Sp :=
    vp.map (LinearIsometryEquiv.ofEq _ _ (congrArg (Submodule.span ℂ) setEq))
  have hZero : LinearMap.ker P≤zeroFiber C U := by
    intro b hb
    apply mem_zeroFiber.mpr
    intro a ha
    have zero : F1 b=0 := by rw [←hP,LinearMap.mem_ker.mp hb]; rfl
    have H : D ⟨a,ha⟩ b=0 := by
      apply v.repr.injective
      funext i
      rw [v.repr_apply_apply]
      change ⟪(v i:E),C a b⟫_ℂ=_
      rw [rows i ⟨a,ha⟩ b,zero,map_zero]
      simp
    exact congrArg Subtype.val H
  have budget := actual_one_relation_normalized_proportional_groups_bound
    C Cp cross noRows fullB U d dimE I P e he hZero L Lnz v vp1
    (by simpa only [hP] using rows) (by simpa only [vp1,OrthonormalBasis.map_apply,
      LinearIsometryEquiv.coe_ofEq_apply,hP] using hvp)
    third G rep repG cls normalize J Jval
  rw [s] at budget
  have full : ∀ u : U,(∀ i,L i u=0)→u=0 := by
    intro u hu
    apply Subtype.ext
    apply fullA
    intro b
    have H : D u b=0 := by
      apply v.repr.injective
      funext i
      rw [v.repr_apply_apply]
      change ⟪(v i:E),C u b⟫_ℂ=_
      rw [rows,hu,zero_mul,map_zero]
      rfl
    exact congrArg Subtype.val H
  apply actual_surplus_one_dimension_from_virtual_group_count d budget L (fun g=>L (rep g)) ?_ full
  intro i
  obtain ⟨q,hq⟩ := J.surjective i
  have H : q.2.1=i := (Jval q).symm.trans hq
  exact ⟨q.1,1,by rw [←H,normalize q.1 _ q.2.2,one_smul]⟩

#print axioms actual_one_relation_with_core_span_three_has_old_dimension_le_surplus
end PPTRank
