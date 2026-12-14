import Suite.RankV10LiteralEdgeBoundBase
import Suite.RankV10ActualOneSidedExtensionProjectedPairing
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical ComplexOrder
set_option maxHeartbeats 4600000
/-- The final splitting in the five-row argument: scalar projected
rows on a genuine spanning family force a retained first-line
summand in the literal original PPT basis. -/
theorem source_spanning_scalar_first_projection_excludes_no_matched_product
    {A B E E' T : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b,C a b=0) → a=0)
    (u : A) (hu : u≠0) (x : T→A)
    (span : Submodule.span ℂ (Set.range x)=⊤)
    (scalar : ∀ i, ∃ c : ℂ, ∀ b,
      (LinearMap.range (C u)).orthogonalProjectionFn (C (x i) b)=c • C u b)
    (noRow : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b)) :
    False := by
  classical
  let S := LinearMap.range (C u)
  let Sp := LinearMap.range (Cp u)
  let PS := S.subtype.comp S.orthogonalProjection.toLinearMap
  let F : A→ₗ[ℂ] B→ₗ[ℂ] E := {
    toFun := fun a => PS.comp (C a)
    map_add' := fun a b => LinearMap.ext fun x => by simp
    map_smul' := fun c a => LinearMap.ext fun x => by simp }
  have hF (a : A) : F a∈Submodule.span ℂ {C u} := by
    have H : a∈Submodule.span ℂ (Set.range x) := span.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun a _ => F a∈Submodule.span ℂ {C u}) ?_ ?_ ?_ ?_ H
    · rintro _ ⟨i,rfl⟩
      obtain ⟨c,hc⟩ := scalar i
      exact Submodule.mem_span_singleton.mpr ⟨c,LinearMap.ext fun b => (hc b).symm⟩
    · change F 0∈Submodule.span ℂ {C u}
      rw [map_zero]
      exact Submodule.zero_mem _
    · intro v w _ _ hv hw
      rw [map_add]; exact Submodule.add_mem _ hv hw
    · intro c v _ hv
      rw [map_smul]; exact Submodule.smul_mem _ _ hv
  have hex : ∃ b₀,C u b₀≠0 :=
    Classical.byContradiction fun H => hu (fullA u fun z => Classical.byContradiction fun hz => H ⟨z,hz⟩)
  obtain ⟨b₀,hb₀⟩ := hex
  let v := C u b₀
  let beta : E→ₗ[ℂ] ℂ := (⟪v,v⟫_ℂ)⁻¹ • (innerSL ℂ v).toLinearMap
  have hv : ⟪v,v⟫_ℂ≠0 := fun H => hb₀ (inner_self_eq_zero.mp H)
  have hbeta : beta v=1 := by
    change (⟪v,v⟫_ℂ)⁻¹*⟪v,v⟫_ℂ=1
    rw [inv_mul_cancel₀ hv]
  let l := beta.comp (PS.comp (C.flip b₀))
  have hEval (a : A) : F a=l a • C u := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (hF a)
    have Q : PS (C a b₀)=r • v := (congrArg (fun F : B→ₗ[ℂ] E => F b₀) hr).symm
    have hh : l a=r := by
      change beta (PS (C a b₀))=r
      rw [Q,map_smul,hbeta,smul_eq_mul,mul_one]
    rw [hh,hr]
  have hlu : l u=1 := by
    change beta (PS v)=1
    have H : PS v=v := Submodule.orthogonalProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ _)
    rw [H,hbeta]
  let P : A→ₗ[ℂ] A := (LinearMap.toSpanSingleton ℂ A u).comp l
  have hp (a : A) (b : B) : S.orthogonalProjectionFn (C a b)=C (P a) b := by
    have H := congrArg (fun F : B→ₗ[ℂ] E => F b) (hEval a)
    change S.orthogonalProjectionFn (C a b)=l a • C u b at H
    change S.orthogonalProjectionFn (C a b)=C (l a • u) b
    rw [H,map_smul,LinearMap.smul_apply]
  have hpp (a : A) (b : B) : Sp.orthogonalProjectionFn (Cp a b)=Cp (P a) b := by
    let Z := Cp a b-Cp (P a) b
    have hZ : Z∈Spᗮ := by
      apply (Submodule.mem_orthogonal _ _).mpr
      rintro _ ⟨w,rfl⟩
      change ⟪Cp u w,Cp a b-Cp (P a) b⟫_ℂ=0
      rw [inner_sub_right]
      change ⟪Cp u w,Cp a b⟫_ℂ-⟪Cp u w,Cp (P a) b⟫_ℂ=0
      rw [g u a w b,g u (P a) w b]
      change ⟪C a w,C u b⟫_ℂ-⟪C (P a) w,C u b⟫_ℂ=0
      rw [←hp a w]
      have H := S.orthogonalProjection_inner_eq_zero (C a w) (C u b) (LinearMap.mem_range_self _ _)
      rw [inner_sub_left] at H
      exact H
    have hQ : Cp (P a) b∈Sp := by
      change Cp (l a • u) b∈LinearMap.range (Cp u)
      refine ⟨star (l a) • b,?_⟩
      simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,starRingEnd_apply]
    have H := Submodule.orthogonalProjection_eq_zero_iff.mpr hZ
    exact sub_eq_zero.mp (by
      have K := congrArg Subtype.val H
      change Sp.orthogonalProjectionFn (Cp a b-Cp (P a) b)=0 at K
      have K' : (Sp.subtype.comp Sp.orthogonalProjection.toLinearMap) (Cp a b-Cp (P a) b)=0 := K
      rw [map_sub] at K'
      change Sp.orthogonalProjectionFn (Cp a b)-Sp.orthogonalProjectionFn (Cp (P a) b)=0 at K'
      have Qself : Sp.orthogonalProjectionFn (Cp (P a) b)=Cp (P a) b :=
        Submodule.orthogonalProjection_eq_self_iff.mpr hQ
      rwa [Qself] at K')
  let t : ℂ := (‖v‖:ℂ)⁻¹
  let V := t • v
  let Vp := t • Cp u b₀
  have ht : t≠0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb₀))
  have hvv : ⟪V,V⟫_ℂ=1 := by
    change ⟪t • v,t • v⟫_ℂ=1
    rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K]
    have H : (‖v‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb₀)
    change starRingEnd ℂ ((‖v‖:ℂ)⁻¹) * ((‖v‖:ℂ)⁻¹ * (‖v‖:ℂ)^2)=1
    have hReal : starRingEnd ℂ (‖v‖:ℂ)=(‖v‖:ℂ) := Complex.conj_ofReal _
    rw [map_inv₀,hReal,pow_two]
    field_simp
  have hpp1 : ⟪Vp,Vp⟫_ℂ=1 := by
    change ⟪t • Cp u b₀,t • Cp u b₀⟫_ℂ=1
    rw [inner_smul_left,inner_smul_right]
    have H := g u u b₀ b₀
    change ⟪Cp u b₀,Cp u b₀⟫_ℂ=⟪v,v⟫_ℂ at H
    rw [H]
    change ⟪t • v,t • v⟫_ℂ=1 at hvv
    rw [inner_smul_left,inner_smul_right] at hvv
    exact hvv
  let r : B→ₗ[ℂ] ℂ := ((innerSL ℂ V).toLinearMap).comp (C u)
  have hz : r b₀≠0 := by
    change ⟪t • v,v⟫_ℂ≠0
    rw [inner_smul_left]
    exact mul_ne_zero (star_ne_zero.mpr ht) hv
  have hVS : V∈S := S.smul_mem _ (LinearMap.mem_range_self _ _)
  have hVSp : Vp∈Sp := Sp.smul_mem _ (LinearMap.mem_range_self _ _)
  have hEq (b : B) : ⟪Vp,Cp u b⟫_ℂ=r b := by
    change ⟪t • Cp u b₀,Cp u b⟫_ℂ=⟪t • v,C u b⟫_ℂ
    rw [inner_smul_left,inner_smul_left]
    exact congrArg ((starRingEnd ℂ) t * ·) (g u u b₀ b)
  apply noRow V Vp l r hvv hpp1 ⟨u,b₀,by rw [hlu,one_mul]; exact hz⟩
  · intro a b
    have H := (Submodule.mem_orthogonal S _).mp (Submodule.sub_orthogonalProjection_mem_orthogonal (C a b)) V hVS
    change ⟪V,C a b-S.orthogonalProjectionFn (C a b)⟫_ℂ=0 at H
    rw [inner_sub_right,sub_eq_zero,hp] at H
    rw [H]
    change ⟪V,C (l a • u) b⟫_ℂ=_
    rw [map_smul,LinearMap.smul_apply,inner_smul_right]
    rfl
  · intro a b
    have H := (Submodule.mem_orthogonal Sp _).mp (Submodule.sub_orthogonalProjection_mem_orthogonal (Cp a b)) Vp hVSp
    change ⟪Vp,Cp a b-Sp.orthogonalProjectionFn (Cp a b)⟫_ℂ=0 at H
    rw [inner_sub_right,sub_eq_zero,hpp] at H
    rw [H]
    change ⟪Vp,Cp (l a • u) b⟫_ℂ=_
    rw [map_smulₛₗ,LinearMap.smul_apply,inner_smul_right,hEq]
    rfl
#print axioms source_spanning_scalar_first_projection_excludes_no_matched_product
end PPTRank
