import Suite.RankV10ActualSharedAxisHyperplane
import Suite.RankV10OriginalThreeD
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
import Suite.RankV10ActualSharedAxisHyperplane
import Suite.RankV10SaturatedAxisExactLines
import Suite.RankV10CommonAffineGraphCoordinateSystem
import Suite.RankV10ActualProjectiveCommutingAxisFullAssembly
import Suite.RankV10CommutingGramProjectionsCoordinateFrame
import Suite.RankV10ActualAxisMassPairUnique
import Suite.RankV10ActualAxisExactProjectiveLineEquations
import Suite.RankV10ProductFreeInnerMixedProjection
import Suite.RankV10InnerRankComparisonProductFree
import Suite.RankV10ActualCommutingOldNormalsOriginalGram
import Suite.RankV10ActualGramWedgePathsCommute
import Suite.RankV10ActualGramCrossNormOneIff
import Suite.RankV10LiteralProductFreeCoreStrictCrossProjectionNorm
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
open scoped InnerProductSpace
/-- Actual common axes make their first labels collinear: at a fixed
label, the projections of every other label sharing the axis are the
same rank-one subspace. The normal-curve direction implication can
therefore be applied to these actual projected images. -/
theorem common_gram_axis_label_vectors_are_collinear_nonzero
    {A E I : Type*} [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (V : I → Submodule ℂ E) (x : I → A) (e : E) (he : e≠0)
    (i j : I) (hij : i≠j) (hi : e ∈ V i) (hj : e ∈ V j)
    (rankOne : ∀ k l, k≠l → e∈V k → e∈V l →
      Module.finrank ℂ (projectedGramSubspace (V k) (V l))=1)
    (direction : ∀ k l m, k≠l → k≠m →
      projectedGramSubspace (V k) (V l)≠⊥ →
      projectedGramSubspace (V k) (V l)=projectedGramSubspace (V k) (V m) →
      x m∈Submodule.span ℂ ({x k,x l}:Set A)) :
    ∀ k, e∈V k → x k∈Submodule.span ℂ ({x i,x j}:Set A) := by
  classical
  intro k hk
  by_cases Hi : k=i
  · subst k; exact Submodule.subset_span (by simp)
  by_cases Hj : k=j
  · subst k; exact Submodule.subset_span (by simp)
  have hp : (V i).orthogonalProjectionFn e=e :=
    Submodule.orthogonalProjection_eq_self_iff.mpr hi
  have hxj : e ∈ projectedGramSubspace (V i) (V j) := ⟨e,hj,hp⟩
  have hxk : e ∈ projectedGramSubspace (V i) (V k) := ⟨e,hk,hp⟩
  have hspan (R : Submodule ℂ E) (hr : e∈R) (hd : Module.finrank ℂ R=1) :
      Submodule.span ℂ {e}=R := by
    have hl : Submodule.span ℂ {e}≤R := Submodule.span_le.mpr (by simpa using hr)
    exact Submodule.eq_of_le_of_finrank_eq hl ((finrank_span_singleton he).trans hd.symm)
  have heq := (hspan _ hxj (rankOne i j hij hi hj)).symm.trans
    (hspan _ hxk (rankOne i k (Ne.symm Hi) hi hk))
  exact direction i j k hij (Ne.symm Hi)
    (fun H => he (by simpa [H] using hxj)) heq

#print axioms common_gram_axis_label_vectors_are_collinear_nonzero

end PPTRank

namespace PPTRank
open scoped InnerProductSpace BigOperators Classical
set_option maxHeartbeats 4500000
theorem actual_commuting_axis_obtains_exact_projective_line_equations_nonzero
    {A E I F : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype I] (hA : Module.finrank ℂ A=3)
    (V : I → Submodule ℂ E) (x : I → A)
    (hPairIndependent : ∀ i j, i≠j → LinearIndependent ℂ (![x i,x j] : Fin 2 → A))
    (axis : F → E) (hAxis : ∀ e, axis e≠0)
    (n : ℕ) (hn : 0<n) (k : I → ℕ) (pos : ∀ i, 0<k i) (small : ∀ i, k i<n)
    (mass : ∀ e, (∑ i, if axis e∈V i then k i else 0)=n)
    (lineMass : ∀ P : Submodule ℂ A, Module.finrank ℂ P=2 →
      (∑ i, if x i ∈ P then k i else 0)≤n)
    (pairUnique : ∀ e f, e≠f → ∀ i j, axis e∈V i → axis f∈V i →
      axis e∈V j → axis f∈V j → i=j)
    (rankOne : ∀ (e : F) i j, i≠j → axis e∈V i → axis e∈V j →
      Module.finrank ℂ (projectedGramSubspace (V i) (V j))=1)
    (direction : ∀ k l m, k≠l → k≠m →
      projectedGramSubspace (V k) (V l)≠⊥ →
      projectedGramSubspace (V k) (V l)=projectedGramSubspace (V k) (V m) →
      x m∈Submodule.span ℂ ({x k,x l}:Set A)) :
    ∃ l : F → A →ₗ[ℂ] ℂ, (∀ e, l e≠0) ∧
      Function.Injective (fun e => LinearMap.ker (l e)) ∧
      (∀ e i, l e (x i)=0 ↔ axis e∈V i) ∧
      (∀ e, ∃ i j, i≠j ∧ axis e∈V i ∧ axis e∈V j) := by
  classical
  let T := {P : Submodule ℂ A // Module.finrank ℂ P=2}
  let occ (e : F) (i : I) := axis e∈V i
  let on (P : T) (i : I) := x i∈P.1
  have hOn (e : F) : ∃ P : T, ∀ i, occ e i → on P i := by
    obtain ⟨i,j,hd,hi,hj⟩ := positive_line_mass_with_small_weights_has_two_labels
      (occ e) k n hn small (mass e)
    let P := Submodule.span ℂ ({x i,x j}:Set A)
    have he : Set.range (![x i,x j] : Fin 2 → A) = {x i,x j} := by
      ext z
      simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · rintro ⟨r,rfl⟩
        fin_cases r <;> simp
      · rintro (rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    have hDim := finrank_span_eq_card (hPairIndependent i j hd)
    rw [he,Fintype.card_fin] at hDim
    exact ⟨⟨P,hDim⟩,fun s hs => common_gram_axis_label_vectors_are_collinear_nonzero
      V x (axis e) (hAxis e) i j hd hi hj (rankOne e) direction s hs⟩
  obtain ⟨P,hExact,hTwo⟩ := saturated_commuting_axes_have_distinct_exact_lines occ on k n
    pos small hn mass (fun j => lineMass j.1 j.2) hOn pairUnique
  choose l hl hk using fun e => codim_one_subspace_is_actual_functional_kernel (P e).1
    (by rw [(P e).2,hA])
  refine ⟨l,hl,fun e f H => P.injective (Subtype.ext ?_),?_,hTwo⟩
  · change LinearMap.ker (l e)=LinearMap.ker (l f) at H
    simpa only [hk] using H
  · intro e i
    rw [←LinearMap.mem_ker,hk]
    exact hExact e i
#print axioms codim_one_subspace_is_actual_functional_kernel
#print axioms positive_line_mass_with_small_weights_has_two_labels
#print axioms actual_commuting_axis_obtains_exact_projective_line_equations_nonzero
end PPTRank

namespace PPTRank
open scoped Matrix BigOperators InnerProductSpace Classical
set_option maxHeartbeats 4500000
theorem actual_commuting_old_normals_force_product_in_original_gram_range_nonzero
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
      projectedGramSubspace (L k) (L l)≠⊥ →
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
    actual_commuting_axis_obtains_exact_projective_line_equations_nonzero hA L x hPairIndependent f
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
#print axioms actual_commuting_old_normals_force_product_in_original_gram_range_nonzero
end PPTRank

namespace PPTRank
open scoped Matrix BigOperators InnerProductSpace Classical
set_option maxHeartbeats 3600000
/-- Literal no-saturation conclusion for a product-free old core:
once the local neighbor rule of the normal-curve argument is available,
a norm-one overlap would force a nonzero product in the original Gram
matrix range. -/
theorem literal_product_free_old_core_strict_cross_projection_norm_nonzero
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
      projectedGramSubspace (L k) (L l)≠⊥ →
      projectedGramSubspace (L k) (L l)=projectedGramSubspace (L k) (L m) →
      x m∈Submodule.span ℂ ({x k,x l}:Set A))
    (hLocal : ∀ i j k, i≠j → i≠k →
      (∃ x∈L i, x∈L j ∧ x≠0) →
      (∃ x∈L i, ∃ y∈L k, ⟪x,y⟫_ℂ≠0) → ∃ x∈L i, x∈L k ∧ x≠0)
    (inj : ∃ x₀, Function.Injective (C x₀)) (full : gramSpan C ⊤ ⊤=⊤)
    (free : ∀ a : Fin 3 → ℂ, ∀ b : Fin n → ℂ,
      let v : Fin 3 × Fin n → ℂ := fun p => a p.1*b p.2
      v≠0 → v∉LinearMap.range
        (actualGramMatrix (fun p : Fin 3 × Fin n => C (d p.1) (e p.2))).mulVecLin) :
    ∀ i j, i≠j → ‖(L j).orthogonalProjection.comp (L i).subtypeL‖<1 := by
  classical
  intro i j hij
  have hBound := gram_cross_projection_norm_le_one (L i) (L j)
  rcases lt_or_eq_of_le hBound with h|h
  · exact h
  exfalso
  have hL (i : I) : 0<Module.finrank ℂ (L i) := by rw [hK]; omega
  letI : Nontrivial (L i) := Module.finrank_pos_iff.mp (hL i)
  have hAxis := (gram_cross_projection_norm_one_iff_nonzero_common_axis (L i) (L j)).mp h
  have hReach := actual_wedge_saturation_gram_neighbors_connected L hCross hCount hL i
  have hc := nonorthogonal_path_unit_propagation_forces_gram_projections_commute L
    hCross hLocal i j hij hAxis hReach
  obtain ⟨a,b,hz,hr⟩ := actual_commuting_old_normals_force_product_in_original_gram_range_nonzero
    hn hA hF d e C x hx hPairIndependent L hNormal hK hPos hSmall hCross hCount lineMass
    direction hc inj full
  exact free a b hz hr
#print axioms literal_product_free_old_core_strict_cross_projection_norm_nonzero
end PPTRank
