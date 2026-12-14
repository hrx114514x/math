import Suite.RankV10ActualProjectiveCommutingAxisFullAssembly
import Suite.RankV10CommutingGramProjectionsCoordinateFrame
import Suite.RankV10ActualAxisMassPairUnique
import Suite.RankV10ActualAxisExactProjectiveLineEquations
import Suite.RankV10ProductFreeInnerMixedProjection
import Suite.RankV10InnerRankComparisonProductFree
namespace PPTRank
open scoped Matrix BigOperators InnerProductSpace Classical
set_option maxHeartbeats 4200000
theorem actual_projected_gram_subspace_finrank_eq_range
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (P S : Submodule ℂ F) :
    Module.finrank ℂ (projectedGramSubspace P S)=
      Module.finrank ℂ (LinearMap.range (P.orthogonalProjection.toLinearMap.comp S.subtype)) := by
  let N := P.orthogonalProjection.toLinearMap.comp S.subtype
  have he : projectedGramSubspace P S = (LinearMap.range N).map P.subtype := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨N ⟨y,hy⟩,⟨⟨y,hy⟩,rfl⟩,rfl⟩
    · rintro ⟨z,⟨y,rfl⟩,rfl⟩
      exact ⟨y.1,y.2,rfl⟩
  rw [he]
  exact (Submodule.equivMapOfInjective P.subtype Subtype.val_injective (LinearMap.range N)).finrank_eq.symm

/-- A full literal Gram system with the saturated source projective normal
configuration cannot have commuting old normal projections and product-free
range. The diagonal frame, axes, incidence line equations, affine chart
and nonzero product row are all produced internally. -/
theorem actual_commuting_old_normals_force_product_in_original_gram_range
    {A B F I : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [Fintype I] {n : ℕ} (hn : 0<n) (hA : Module.finrank ℂ A=3)
    (hF : Module.finrank ℂ F=n+1)
    (d : Basis (Fin 3) ℂ A) (e : Basis (Fin n) ℂ B)
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (x : I → A) (hx : ∀ i, x i≠0)
    (hPairIndependent : ∀ i j, i≠j → LinearIndependent ℂ (![x i,x j] : Fin 2 → A))
    (L : I → Submodule ℂ F) (hNormal : ∀ i, L i=(LinearMap.range (C (x i)))ᗮ)
    (hK : ∀ i, Module.finrank ℂ (L i)=Module.finrank ℂ (LinearMap.ker (C (x i)))+1)
    (hPos : ∀ i, 0<Module.finrank ℂ (LinearMap.ker (C (x i))))
    (hSmall : ∀ i, Module.finrank ℂ (LinearMap.ker (C (x i)))<n)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ F).choose 2)
    (lineMass : ∀ P : Submodule ℂ A, Module.finrank ℂ P=2 →
      (∑ i, if x i∈P then Module.finrank ℂ (LinearMap.ker (C (x i))) else 0)≤n)
    (direction : ∀ k l m, k≠l → k≠m →
      projectedGramSubspace (L k) (L l)=projectedGramSubspace (L k) (L m) →
      x m∈Submodule.span ℂ ({x k,x l}:Set A))
    (commute : ∀ i j (v : F), ((L i).orthogonalProjection ((L j).orthogonalProjection v : F) : F) =
      ((L j).orthogonalProjection ((L i).orthogonalProjection v : F) : F))
    (inj : ∃ x₀, Function.Injective (C x₀))
    (full : gramSpan C ⊤ ⊤ = ⊤) :
    ∃ a : Fin 3 → ℂ, ∃ b : Fin n → ℂ,
      let v : Fin 3 × Fin n → ℂ := fun p => a p.1*b p.2
      v≠0 ∧ v∈LinearMap.range
        (actualGramMatrix (fun p : Fin 3 × Fin n => C (d p.1) (e p.2))).mulVecLin := by
  classical
  let k (i : I) := Module.finrank ℂ (LinearMap.ker (C (x i)))
  obtain ⟨f₀,hS₀⟩ := commuting_gram_projections_have_simultaneous_coordinate_subspaces L commute
  let f := f₀.reindex (finCongr hF)
  let S (i : I) : Set (Fin (n+1)) := {j | f j∈L i}
  have hS (i) : L i=Submodule.span ℂ (f '' S i) := by
    rw [hS₀ i]
    congr 1
    ext x
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨finCongr hF j, by simpa [S,f] using hj, by simp [f]⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(finCongr hF).symm j,by simpa [S,f] using hj,by simp [f]⟩
  have hMass (a : Fin (n+1)) : (∑ i, if a∈S i then k i else 0)=n := by
    have H := actual_commuting_axis_has_exact_total_weight f L S hS hCross hCount
      (fun i => by rw [hK]; omega) a
    simpa [hK,k,hF] using H
  have hUniq (a b : Fin (n+1)) (hab : a≠b) (i j : I) :
      a∈S i → b∈S i → a∈S j → b∈S j → i=j :=
    actual_cross_rank_one_enforces_axis_pair_uniqueness f L hCross a b hab i j
  have hRank (a : Fin (n+1)) (i j : I) (hij : i≠j) (hi : f a∈L i) (hj : f a∈L j) :
      Module.finrank ℂ (projectedGramSubspace (L i) (L j))=1 := by
    have hUpper := actual_projected_gram_subspace_finrank_eq_range (L i) (L j)
    rw [hUpper]
    have h1 := hCross j i (Ne.symm hij)
    have h2 : 1 ≤ Module.finrank ℂ
      (LinearMap.range ((L i).orthogonalProjection.toLinearMap.comp (L j).subtype)) := by
      let K := LinearMap.range ((L i).orthogonalProjection.toLinearMap.comp (L j).subtype)
      have hv : (⟨f a,hi⟩ : L i)∈K :=
        ⟨⟨f a,hj⟩,Subtype.ext (Submodule.orthogonalProjection_eq_self_iff.mpr hi)⟩
      have hnz : (⟨f a,hi⟩:L i)≠0 := fun H => f.orthonormal.ne_zero a (congrArg Subtype.val H)
      have hspan : Submodule.span ℂ ({⟨f a,hi⟩}:Set (L i))≤K :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr hv
      simpa [finrank_span_singleton hnz] using Submodule.finrank_mono hspan
    exact le_antisymm h1 h2
  obtain ⟨ell,hEll,hDistinct,hExact,hTwo⟩ :=
    actual_commuting_axis_obtains_exact_projective_line_equations hA L x hPairIndependent f
      f.orthonormal.ne_zero n hn k hPos hSmall hMass lineMass hUniq hRank direction
  have hProj (i j) (p q : ℂ) (hp : p≠0) (hq : q≠0) (H : p • x i=q • x j) : i=j := by
    by_cases h : i=j
    · exact h
    have G := (LinearIndependent.pair_iff.mp (hPairIndependent i j h)) p (-q)
      (by rw [neg_smul,←H,add_neg_cancel])
    exact (hp G.1).elim
  obtain ⟨i,l,r,hrow⟩ := actual_projective_commuting_axis_configuration_has_factored_gram_row
    hA e f C x hx hProj L hNormal S hS ell hEll hDistinct hExact hTwo hUniq
      (fun i => (hMass i).ge) inj
  have hSpan : Submodule.span ℂ (Set.range (fun p : Fin 3 × Fin n => C (d p.1) (e p.2)))=⊤ := by
    rw [←gramSpan_top_eq_basis_rectangle_span,full]
  have hUnit : ⟪f i,f i⟫_ℂ=1 := by simpa using (orthonormal_iff_ite.mp f.orthonormal i i)
  have hnz : ∃ a b, l (d a)*r (e b)≠0 := by
    by_cases H : ∃ a b, l (d a)*r (e b)≠0
    · exact H
    exfalso
    let T := (innerSL ℂ (f i)).toLinearMap
    have hLe : Submodule.span ℂ (Set.range (fun p : Fin 3 × Fin n => C (d p.1) (e p.2)))
        ≤ LinearMap.ker T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨a,b⟩,rfl⟩
      apply LinearMap.mem_ker.mpr
      change ⟪f i,C (d a) (e b)⟫_ℂ=0
      rw [hrow]
      exact Classical.byContradiction (fun h => H ⟨a,b,h⟩)
    have hZ : ⟪f i,f i⟫_ℂ=0 := LinearMap.mem_ker.mp (hLe (hSpan.symm ▸ Submodule.mem_top))
    exact one_ne_zero (hUnit.symm.trans hZ)
  exact ⟨fun i => star (l (d i)),fun j => star (r (e j)),
    abstract_product_row_forces_product_in_range (fun a b => C (d a) (e b)) _ rfl (f i)
      hUnit (fun i => l (d i)) (fun j => r (e j)) (fun a b => hrow (d a) (e b)) hnz⟩
#print axioms actual_commuting_old_normals_force_product_in_original_gram_range
end PPTRank
