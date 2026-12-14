import Suite.RankV10EdgeZeroSurplusTwoClasses
import Suite.RankV10TwoActualGroupsCommonFiberBudget
import Suite.RankV10GeneralSegreHopfDescent
import Suite.RankV10TwoActualOldClassesRigidSlice
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical ComplexOrder
set_option maxHeartbeats 5100000
/-- The source quotient's second zero fiber fits in the common old fiber.
The two genuine orthogonal old classes force this fiber to spend four ranks. -/
theorem actual_last_five_quotient_zero_fiber_dimension_budget
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b,C a b=0) → a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (hA : Module.finrank ℂ A=5) (hE : Module.finrank ℂ E=Module.finrank ℂ B+2)
    (max : ∀ b : B,b≠0 → Module.finrank ℂ (LinearMap.ker (C.flip b))≤2)
    (u : A) (hu : u≠0)
    (W : Submodule ℂ A) (hW : IsCompl (Submodule.span ℂ {u}) W)
    (firstTwo : ∀ a : A,a≠0 → 2≤Module.finrank ℂ (LinearMap.range (C a)))
    (noRow : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b)) :
    ∀ (z : W) (y : LinearMap.ker (C u)), z≠0 → y≠0 → C z y=0 →
      Module.finrank ℂ (LinearMap.ker ((C z).comp (LinearMap.ker (C u)).subtype))+4≤
        Module.finrank ℂ B := by
  classical
  intro z y hz0 hy hzy
  let V := LinearMap.ker (C.flip (y:B))
  have huV : u∈V := y.2
  have hzV : (z:A)∈V := hzy
  let u' : V := ⟨u,huV⟩
  let z' : V := ⟨z,hzV⟩
  have hy0 : (y:B)≠0 := fun H => hy (Subtype.ext H)
  have hzA : (z:A)≠0 := fun H => hz0 (Subtype.ext H)
  have hzSpan : (z:A)∉Submodule.span ℂ {u} :=
    fun H => hzA ((Submodule.disjoint_def.mp hW.disjoint) _ H z.2)
  have lin : LinearIndependent ℂ (![u',z'] : Fin 2→V) := by
    apply LinearIndependent.pair_iff.mpr
    intro r s eq
    have E := congrArg Subtype.val eq
    change r • u+s • (z:A)=0 at E
    have hs : s=0 := by
      apply Classical.byContradiction
      intro H
      apply hzSpan
      refine Submodule.mem_span_singleton.mpr ⟨-(s⁻¹*r),?_⟩
      have G := congrArg (fun v : A => s⁻¹ • v) (eq_neg_of_add_eq_zero_right E)
      simpa only [smul_neg,smul_smul,inv_mul_cancel₀ H,one_smul,neg_smul] using G.symm
    refine ⟨?_,hs⟩
    simp only [hs,zero_smul,add_zero,smul_eq_zero] at E
    exact E.resolve_right hu
  have hDim : Module.finrank ℂ V=2 := by
    have h := lin.fintype_card_le_finrank
    rw [Fintype.card_fin] at h
    exact le_antisymm (max y hy0) h
  have hyV : (y:B)∈zeroFiber C V := by
    apply mem_zeroFiber.mpr
    intro a ha
    exact ha
  have hv : 0<Module.finrank ℂ (zeroFiber C V) := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨y,hyV⟩,fun H => hy0 (congrArg Subtype.val H)⟩
  obtain ⟨H,hVH⟩ := Submodule.exists_isCompl V
  have hp : Module.finrank ℂ H=3 := by
    have H := Submodule.finrank_add_eq_of_isCompl hVH
    rw [hDim,hA] at H
    omega
  have hmax (b : B) (hb : b≠0) : Module.finrank ℂ (LinearMap.ker (C.flip b))≤Module.finrank ℂ V := by
    rw [hDim]
    exact max b hb
  have hr := complex_gram_product_free_dimension_bound C H (zeroFiber C V) (by omega) hv
    (fun a ha ha0 b hb hb0 => maximal_fiber_no_product_zero C V H hVH.disjoint hmax ha ha0 hb hb0)
  have hSurp : surplus C V=0 := by
    have H := rectangle_rank_budget (C:=C) (Cp:=fun a b => Cp a b) g
      (compressed_local_rank_bound_from_crossgram C (fun a b => Cp a b) g) V H 2 hE hr
    rw [hp] at H
    omega
  obtain ⟨l₁,l₂,T₁,T₂,fac,ort,hBoth,hKer⟩ :=
    row_exclusion_two_dimensional_zero_surplus_actual_two_classes C Cp g fullA fullB V hSurp noRow hDim hE
  have hVbound :=
    (two_actual_old_groups_force_five_columns_and_three_selected_kernel C V hDim
      (zeroFiber C V) hv rfl hSurp (compressed_local_rank_bound_from_crossgram C (fun a b => Cp a b) g)
      firstTwo l₁ l₂ T₁ T₂ fac ort hBoth).1
  have hSpan := lin.span_eq_top_of_card_eq_finrank (by simpa using hDim.symm)
  let T := LinearMap.ker ((C z).comp (LinearMap.ker (C u)).subtype)
  let J : T →ₗ[ℂ] B := (LinearMap.ker (C u)).subtype.comp T.subtype
  have hmem (t : T) : J t∈zeroFiber C V := by
    apply mem_zeroFiber.mpr
    intro a ha
    let F : V →ₗ[ℂ] E := (C.flip (J t)).comp V.subtype
    have hL : Submodule.span ℂ (Set.range (![u',z'] : Fin 2→V))≤LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact (t.1 : LinearMap.ker (C u)).2
      · exact t.2
    exact hL (hSpan.symm ▸ (show (⟨a,ha⟩ : V)∈⊤ from Submodule.mem_top))
  let G : T →ₗ[ℂ] zeroFiber C V := J.codRestrict (zeroFiber C V) hmem
  have hInj : Function.Injective G := by
    intro a b h
    have k : J a=J b := congrArg (fun c : zeroFiber C V => (c:B)) h
    exact Subtype.ext (Subtype.ext k)
  exact (Nat.add_le_add_right (LinearMap.finrank_le_finrank_of_injective hInj) 4).trans hVbound
#print axioms actual_last_five_quotient_zero_fiber_dimension_budget
end PPTRank
