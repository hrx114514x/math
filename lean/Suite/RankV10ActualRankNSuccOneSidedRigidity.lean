import Suite.RankV10ActualProductFreeOneSidedRigidityProjected
import Suite.RankV10ActualProjectiveZeroLineNullityMassBound
import Suite.RankV10ActualPrimedOldNormalCover
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical
set_option maxHeartbeats 5700000
/-- Source one-sided rigidity at paired rank n+1. Only actual finite projective zeros and their exact Chern mass are supplied; all projection, axis, interpolation and concurrency premises are derived. -/
theorem actual_rank_n_succ_one_sided_rigidity
    {A B E E' J : Type} [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A →ₛₗ[starRingEnd ℂ] B →ₗ[ℂ] E') (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (hA : Module.finrank ℂ A=3) (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (hEp : Module.finrank ℂ E'=Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (x : J → A) (hx : ∀ i,x i≠0)
    (hx' : ∀ i j, i≠j → x j∉Submodule.span ℂ {x i})
    (hK : ∀ i, LinearMap.ker (C (x i))≠⊥)
    (hSmall : ∀ i, Module.finrank ℂ (LinearMap.ker (C (x i)))<Module.finrank ℂ B)
    (hAll : ∀ a, a≠0 → ¬ Function.Injective (C a) → ∃ j, a∈Submodule.span ℂ {x j})
    (count : (∑ j,(Module.finrank ℂ (LinearMap.ker (C (x j)))+1).choose 2)=
      (Module.finrank ℂ B+1).choose 2)
    (d : Basis (Fin 3) ℂ A) (e : Basis (Fin (Module.finrank ℂ B)) ℂ B)
    (hn : 0<Module.finrank ℂ B)
    (full : gramSpan C ⊤ ⊤=⊤)
    (free : ∀ a : Fin 3 → ℂ, ∀ b : Fin (Module.finrank ℂ B) → ℂ,
      let v : Fin 3 × Fin (Module.finrank ℂ B) → ℂ := fun p => a p.1*b p.2
      v≠0 → v∉LinearMap.range
        (actualGramMatrix (fun p : Fin 3 × Fin (Module.finrank ℂ B) => C (d p.1) (e p.2))).mulVecLin)
    (D : B→ₗ[ℂ] E) (Dp : B→E')
    (mix : ∀ v w a, ⟪D v,C a w⟫_ℂ=⟪Cp a v,Dp w⟫_ℂ)
    : ∃ u : A, (∀ v,D v=C u v) ∧ (∀ v,Dp v=Cp u v) := by
  classical
  let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
  let Lp (j : J) := Submodule.span ℂ {z | ∃ a b, b∈LinearMap.ker (C (x j)) ∧ z=Cp a b}
  let k (j : J) := Module.finrank ℂ (LinearMap.ker (C (x j)))
  have hPair (i j : J) (hij : i≠j) : LinearIndependent ℂ (![x i,x j] : Fin 2 → A) := by
    apply LinearIndependent.pair_iff.mpr
    intro a b H
    have hb : b=0 := by
      by_contra hz
      apply hx' i j hij
      refine Submodule.mem_span_singleton.mpr ⟨-(b⁻¹*a),?_⟩
      have h' := congrArg (fun t : A => b⁻¹ • t) (eq_neg_of_add_eq_zero_right H)
      simpa only [smul_neg,smul_smul,inv_mul_cancel₀ hz,one_smul,neg_smul] using h'.symm
    refine ⟨?_,hb⟩
    simp only [hb,zero_smul,add_zero,smul_eq_zero] at H
    exact H.resolve_right (hx i)
  have hProj (i j : J) (a b : ℂ) (ha : a≠0) (hb : b≠0) (H : a • x i=b • x j) : i=j := by
    by_contra hij
    exact ha ((LinearIndependent.pair_iff.mp (hPair i j hij)) a (-b)
      (by rw [H,neg_smul,add_neg_cancel])).1
  have hLine (P : Submodule ℂ A) (hP : Module.finrank ℂ P=2) :
      (∑ j, if x j∈P then Module.finrank ℂ (LinearMap.ker (C (x j))) else 0)≤Module.finrank ℂ B :=
    actual_finite_projective_zero_line_nullity_mass_bound C hE x hx hProj hAll P hP
  have hInj : ∃ a, Function.Injective (C a) := by
    let S := insert (⊥ : Submodule ℂ A) (Finset.univ.image (fun j => Submodule.span ℂ {x j}))
    have hS : ∀ T∈S,T≠⊤ := by
      intro T hT HH
      rcases Finset.mem_insert.mp hT with rfl|hT
      · have H := congrArg (fun T : Submodule ℂ A => Module.finrank ℂ T) HH
        change Module.finrank ℂ (⊥:Submodule ℂ A)=Module.finrank ℂ (⊤:Submodule ℂ A) at H
        rw [finrank_bot,finrank_top,hA] at H
        omega
      · obtain ⟨j,_,hEq⟩ := Finset.mem_image.mp hT
        have H := finrank_span_singleton (K:=ℂ) (hx j)
        rw [hEq,HH,finrank_top,hA] at H
        omega
    obtain ⟨a,ha⟩ := exists_avoiding_finset_proper_complex_submodules S hS
    have ha0 : a≠0 := fun H => ha _ (Finset.mem_insert_self ..) (by simp [H])
    refine ⟨a,?_⟩
    apply Classical.byContradiction
    intro H
    obtain ⟨j,hj⟩ := hAll a ha0 H
    exact ha _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hj
  have hDim (j : J) : Module.finrank ℂ (L j)=k j+1 := by
    obtain ⟨f,hf⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x j) (hx j)
    have K := three_by_n_zero_component_image_dimension C (fun a b => Cp a b) g f hE htwo (by rw [hf]; exact hK j)
    rwa [hf] at K
  have hCross (i j : J) (hij : i≠j) : Module.finrank ℂ (LinearMap.range
    ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1 := by
    obtain ⟨f,hf⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x j) (hx j)
    have H := actual_old_zero_fiber_cross_projection_rank_le_one C (fun a b => Cp a b) g f hE htwo
      (by rw [hf]; exact hK j) (x i) (by rw [hf]; exact hx' j i hij.symm)
    dsimp only at H
    rwa [hf] at H
  have hCount : (∑ j,(Module.finrank ℂ (L j)).choose 2)=(Module.finrank ℂ E).choose 2 := by
    simpa only [hDim,hE] using count
  obtain ⟨hNormalp,coverp⟩ := actual_primed_old_normals_equal_normal_and_cover C Cp g hA d hn hEp htwo x hx hx' hK count
  have hD (j : J) (b : B) (hb : b∈LinearMap.ker (C (x j))) : D b∈L j := by
    change D b∈gramSpan C ⊤ (LinearMap.ker (C (x j)))
    rw [actual_three_by_n_old_fiber_eq_normal C (fun a b => Cp a b) g hA hE htwo (x j) (hx j) (hK j)]
    apply (Submodule.mem_orthogonal' _ _).mpr
    rintro _ ⟨v,rfl⟩
    rw [mix,(paired_zeros g (x j) b).mp (show C (x j) b=0 from hb),inner_zero_left]
  have hDp (j : J) (b : B) (hb : b∈LinearMap.ker (C (x j))) : Dp b∈Lp j := by
    change Dp b∈Submodule.span ℂ {z | ∃ a c, c∈LinearMap.ker (C (x j)) ∧ z=Cp a c}
    have Hp := hNormalp j
    dsimp only at Hp
    rw [Hp]
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    rw [←mix,show C (x j) b=0 from hb,inner_zero_right]
  exact actual_product_free_one_sided_rigidity_projected_old_gram C Cp g hA hE htwo x hx hx' hPair hK hSmall hLine
    hCross hCount d e hn hInj full free D Dp mix hD hDp coverp
#print axioms actual_rank_n_succ_one_sided_rigidity
end PPTRank
