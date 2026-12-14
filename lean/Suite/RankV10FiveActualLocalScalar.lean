import Suite.RankV10ActualZeroSurplusTwoClasses
import Suite.RankV10GeneralSegreHopfDescent
import Suite.RankV10TwoActualOldClassesRigidSlice
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical ComplexOrder
set_option maxHeartbeats 5100000
/-- Actual b*=2 source local scalar condition, derived from rank
budget, the genuine two proportionality classes, and the true
maximal two-dimensional zero fibers. -/
theorem literal_last_five_maximal_zero_plane_scalar_projection
    {A B E E' I J : Type} [Fintype I] [Fintype J]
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
    (fullW : ∀ z : W, (∀ b : LinearMap.ker (C u), C z b=0) → z=0)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0≤r ∧ Y=(r:ℂ) • X)
    (hRank : 2≤Module.finrank ℂ (LinearMap.range X.mulVecLin)) :
    ∀ (z : W) (y : LinearMap.ker (C u)), y≠0 → C z y=0 →
      ∃ c : ℂ, ∀ b, (LinearMap.range (C u)).orthogonalProjectionFn (C z b)=c • C u b := by
  classical
  intro z y hy hzy
  by_cases hz0 : z=0
  · exact ⟨0,fun b => by simp [hz0]⟩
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
    literal_extreme_two_dimensional_zero_surplus_actual_two_classes C Cp g fullA fullB V hSurp a b X hX extreme hRank hDim hE
  have hhit : ∃ w : LinearMap.ker (C u), C z w≠0 := by
    apply Classical.byContradiction
    intro no
    apply hz0
    exact fullW z fun w => Classical.byContradiction fun h => no ⟨w,h⟩
  obtain ⟨w,hw⟩ := hhit
  have hOutside : (w:B)∉zeroFiber C V := fun H => hw (mem_zeroFiber.mp H z hzV)
  have nz : T₁ w≠0 ∨ T₂ w≠0 := by
    by_cases H : T₁ w=0
    · exact Or.inr (fun G => hOutside ((hKer w).mp ⟨H,G⟩))
    · exact Or.inl H
  let D := C.comp V.subtype
  have hu' : u'≠0 := fun H => hu (congrArg Subtype.val H)
  exact two_actual_orthogonal_old_classes_force_rigid_slice D l₁ l₂ T₁ T₂ fac ort u'
    (hBoth u' hu') w w.2 nz z'
#print axioms literal_last_five_maximal_zero_plane_scalar_projection
end PPTRank
