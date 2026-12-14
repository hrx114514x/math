import Suite.RankV10ActualCrossedGramSharedAxisPropagates
import Suite.RankV10StrictNormNonzeroDirection
import Suite.RankV10ActualNeighborBinaryPencilNormalCurve
import Suite.RankV10ActualFiniteNeighborParameterGrouping
import Suite.RankV10ActualDistinctNeighborParametersOffLine
import Suite.RankV10ActualNeighborGroupLineCap
import Suite.RankV10ActualCrossedNormalLineProjectiveIncidenceIff
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical
set_option maxHeartbeats 5700000
/-- Actual old crossed-Gram fibers have strict cross projection norms: norm-one yields a literal nonzero product in the original Gram range. -/
theorem actual_crossed_gram_old_core_strict_norm
    {A B E E' J : Type} [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E') (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A=3) (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (x : J → A) (hx : ∀ i,x i≠0)
    (hx' : ∀ i j, i≠j → x j∉Submodule.span ℂ {x i})
    (hPair : ∀ i j, i≠j → LinearIndependent ℂ (![x i,x j] : Fin 2 → A))
    (hK : ∀ i, LinearMap.ker (C (x i))≠⊥)
    (hSmall : ∀ i, Module.finrank ℂ (LinearMap.ker (C (x i)))<Module.finrank ℂ B)
    (hLineMass : ∀ P : Submodule ℂ A, Module.finrank ℂ P=2 →
      (∑ i, if x i∈P then Module.finrank ℂ (LinearMap.ker (C (x i))) else 0)≤Module.finrank ℂ B)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ (LinearMap.range
       ((gramSpan C ⊤ (LinearMap.ker (C (x j)))).orthogonalProjection.toLinearMap.comp
        (gramSpan C ⊤ (LinearMap.ker (C (x i)))).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (gramSpan C ⊤ (LinearMap.ker (C (x i))))).choose 2)=
      (Module.finrank ℂ E).choose 2)
    (d : Basis (Fin 3) ℂ A) (e : Basis (Fin (Module.finrank ℂ B)) ℂ B)
    (hn : 0<Module.finrank ℂ B)
    (inj : ∃ a, Function.Injective (C a)) (full : gramSpan C ⊤ ⊤=⊤)
    (free : ∀ a : Fin 3 → ℂ, ∀ b : Fin (Module.finrank ℂ B) → ℂ,
      let v : Fin 3 × Fin (Module.finrank ℂ B) → ℂ := fun p => a p.1*b p.2
      v≠0 → v∉LinearMap.range
        (actualGramMatrix (fun p : Fin 3 × Fin (Module.finrank ℂ B) => C (d p.1) (e p.2))).mulVecLin) :
    let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
    ∀ i j, i≠j → ‖(L j).orthogonalProjection.comp (L i).subtypeL‖<1 := by
  classical
  dsimp only
  let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
  let k (j : J) := Module.finrank ℂ (LinearMap.ker (C (x j)))
  let n := Module.finrank ℂ B
  have hDim (j : J) : Module.finrank ℂ (L j)=k j+1 := by
    obtain ⟨e,he⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x j) (hx j)
    have K := three_by_n_zero_component_image_dimension C Cp g e hE htwo (by rw [he]; exact hK j)
    rw [he] at K
    exact K
  have hPos (j : J) : 0<k j := by
    letI : Nontrivial (LinearMap.ker (C (x j))) := Submodule.nontrivial_iff_ne_bot.mpr (hK j)
    exact Module.finrank_pos
  have hNormal (i : J) : L i=(LinearMap.range (C (x i)))ᗮ := by
    let R := LinearMap.range (C (x i))
    have le : L i≤Rᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,_,b,hb,rfl⟩
      apply (Submodule.mem_orthogonal R _).mpr
      rintro _ ⟨v,rfl⟩
      exact (orthog_of_product_zero g (show C (x i) b=0 from hb) a v).1
    apply Submodule.eq_of_le_of_finrank_eq le
    have H := Submodule.finrank_add_finrank_orthogonal R
    have K := LinearMap.finrank_range_add_finrank_ker (C (x i))
    change Module.finrank ℂ R+k i=n at K
    rw [hE] at H
    change Module.finrank ℂ R + Module.finrank ℂ (Rᗮ) = n+1 at H
    rw [hDim]
    omega
  have hLaw (i j l : J) (hij : actualGramNeighbor L i j) (hil : actualGramNeighbor L i l) :
      projectedGramSubspace (L i) (L j)=projectedGramSubspace (L i) (L l) ↔
      x l∈Submodule.span ℂ ({x i,x j}:Set A) := by
    obtain ⟨e,he⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x i) (hx i)
    have H := actual_crossed_normal_line_projective_incidence_iff C Cp g e hE htwo
      (by rw [he]; exact hK i) (x j) (x l)
      (by rw [he]; exact hx' i j hij.1) (by rw [he]; exact hx' i l hil.1)
      (by rw [he]; exact (actual_gram_neighbor_is_symmetric L hij).2)
      (by rw [he]; exact (actual_gram_neighbor_is_symmetric L hil).2)
    dsimp only at H
    rw [he] at H
    exact H
  have direction (i j l : J) (hij : i≠j) (hil : i≠l)
      (nz : projectedGramSubspace (L i) (L j)≠⊥)
      (eq : projectedGramSubspace (L i) (L j)=projectedGramSubspace (L i) (L l)) :
      x l∈Submodule.span ℂ ({x i,x j}:Set A) := by
    have hNI := actual_gram_neighbor_is_symmetric L (actual_projected_nonzero_range_gives_neighbor L j i (Ne.symm hij) nz)
    have hNL := actual_gram_neighbor_is_symmetric L (actual_projected_nonzero_range_gives_neighbor L l i (Ne.symm hil) (eq ▸ nz))
    exact (hLaw i j l hNI hNL).mp eq
  have hLocal := actual_crossed_gram_shared_axis_propagates C Cp g hA hE htwo x hx hx' hPair hK hSmall hLineMass hCross hCount
  exact literal_product_free_old_core_strict_cross_projection_norm_nonzero hn hA hE d e C x hx hPair L hNormal hDim hPos hSmall hCross hCount hLineMass direction hLocal inj full free
#print axioms actual_crossed_gram_old_core_strict_norm
end PPTRank
