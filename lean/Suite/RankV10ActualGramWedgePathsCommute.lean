import Suite.RankV10RankOneIntersectionProjectionCommutes
import Mathlib.Logic.Relation
import Suite.RankV10ExteriorUnitEdgePathPropagation
namespace PPTRank
open scoped InnerProductSpace BigOperators
open Matrix
set_option maxHeartbeats 2400000
private def gramSubspaceAreNeighbors {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L K : Submodule ℂ E) : Prop :=
  ∃ x ∈ L, ∃ y ∈ K, ⟪x,y⟫_ℂ≠0

private def gramSubspaceShareAxis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L K : Submodule ℂ E) : Prop :=
  ∃ x ∈ L, x∈K ∧ x≠0

/-- The local shared-axis rule, propagated along actual nonorthogonal paths,
forces the whole family of actual rank-one-overlap Gram projections to commute. -/
theorem nonorthogonal_path_unit_propagation_forces_gram_projections_commute
    {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E)
    (hRank : ∀ i j, i≠j → Module.finrank ℂ
       (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype)) ≤ 1)
    (hLocal : ∀ i j k, i≠j → i≠k →
      (∃ x∈L i, x∈L j ∧ x≠0) →
      (∃ x∈L i, ∃ y∈L k, ⟪x,y⟫_ℂ≠0) → ∃ x∈L i, x∈L k ∧ x≠0)
    (i₀ j₀ : J) (hDifferent : i₀≠j₀) (hOrig : ∃ x∈L i₀, x∈L j₀ ∧ x≠0)
    (hConn : ∀ i, Relation.ReflTransGen
      (fun a b => a≠b ∧ ∃ x∈L a, ∃ y∈L b, ⟪x,y⟫_ℂ≠0) i₀ i) :
    ∀ i j (v : E), ((L i).orthogonalProjection ((L j).orthogonalProjection v : E) : E) =
      ((L j).orthogonalProjection ((L i).orthogonalProjection v : E) : E) := by
  classical
  let R a b := a≠b ∧ gramSubspaceAreNeighbors (L a) (L b)
  let S a b := a≠b ∧ gramSubspaceShareAxis (L a) (L b)
  have hS (i j) (hs : S i j) : S j i := by
    obtain ⟨hd,x,hi,hj,hx⟩ := hs
    exact ⟨hd.symm,x,hj,hi,hx⟩
  have hStep (i j k) (hs : S i j) (hr : R i k) : S i k :=
    ⟨hr.1,hLocal i j k hs.1 hr.1 hs.2 hr.2⟩
  have reach (i : J) : ∃ j, S i j := by
    have H : Relation.ReflTransGen R i₀ i := hConn i
    induction H with
    | refl => exact ⟨j₀,hDifferent,hOrig⟩
    | tail path edge ih =>
      obtain ⟨l,hl⟩ := ih
      exact ⟨_,hS _ _ (hStep _ l _ hl edge)⟩
  intro i j v
  by_cases hij : i=j
  · subst j
    rfl
  by_cases h : gramSubspaceAreNeighbors (L i) (L j)
  · obtain ⟨k,hk⟩ := reach i
    obtain ⟨_,x,hi,hj,hx⟩ := hStep i k j hk ⟨hij,h⟩
    exact rank_one_cross_projections_with_common_axis_commute (L i) (L j)
      (hRank i j hij) (hRank j i (Ne.symm hij)) x hx hi hj v
  · have hZ (x : E) (hx : x∈L i) (y : E) (hy : y∈L j) : ⟪x,y⟫_ℂ=0 := by
      exact Classical.byContradiction (fun hh => h ⟨x,hx,y,hy,hh⟩)
    have hP : (L i).orthogonalProjection ((L j).orthogonalProjection v : E)=0 :=
      Submodule.orthogonalProjection_eq_zero_iff.mpr
        ((Submodule.mem_orthogonal _ _).mpr fun x hx => hZ x hx _ ((L j).orthogonalProjection v).2)
    have hQ : (L j).orthogonalProjection ((L i).orthogonalProjection v : E)=0 :=
      Submodule.orthogonalProjection_eq_zero_iff.mpr
        ((Submodule.mem_orthogonal' _ _).mpr fun y hy => hZ _ ((L i).orthogonalProjection v).2 y hy)
    rw [hP,hQ]
    rfl
#print axioms nonorthogonal_path_unit_propagation_forces_gram_projections_commute
theorem actual_wedge_saturation_gram_neighbors_connected
    {E J : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (L : J → Submodule ℂ E)
    (hCross : ∀ i j, i ≠ j →
      Module.finrank ℂ (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype)) ≤ 1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2) = (Module.finrank ℂ E).choose 2)
    (pos : ∀ j, 0<Module.finrank ℂ (L j)) (i j : J) :
    Relation.ReflTransGen (fun a b => a≠b ∧
      ∃ x∈L a, ∃ y∈L b, ⟪x,y⟫_ℂ≠0) i j := by
  classical
  let n (i : J) := Module.finrank ℂ (L i)
  let I := Fin (Module.finrank ℂ E)
  let c (i : J) (a : Fin (n i)) : I → ℂ := fun k =>
    (stdOrthonormalBasis ℂ E).repr ((stdOrthonormalBasis ℂ (L i) a : L i):E) k
  have hp (x y : E) :
      coordinateHermitianPairing (fun k => (stdOrthonormalBasis ℂ E).repr x k)
        (fun k => (stdOrthonormalBasis ℂ E).repr y k) = inner (𝕜 := ℂ) x y := by
    rw [← (stdOrthonormalBasis ℂ E).repr.inner_map_map x y,EuclideanSpace.inner_eq_star_dotProduct]
    unfold coordinateHermitianPairing dotProduct
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hON (j : J) (a b : Fin (n j)) : coordinateHermitianPairing (c j a) (c j b) =
      if a=b then 1 else 0 := by
    rw [show coordinateHermitianPairing (c j a) (c j b) = _ from hp _ _]
    exact (orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ (L j)).orthonormal) a b
  have hDet (i j : J) (hij : i ≠ j) (a b : Fin (n i)) (p q : Fin (n j)) :
      coordinateHermitianPairing (c i a) (c j p) * coordinateHermitianPairing (c i b) (c j q) =
      coordinateHermitianPairing (c i a) (c j q) * coordinateHermitianPairing (c i b) (c j p) := by
    rw [show coordinateHermitianPairing (c i a) (c j p) = _ from hp _ _,
      show coordinateHermitianPairing (c i b) (c j q) = _ from hp _ _,
      show coordinateHermitianPairing (c i a) (c j q) = _ from hp _ _,
      show coordinateHermitianPairing (c i b) (c j p) = _ from hp _ _]
    exact rank_one_orthogonal_cross_projection_determinant_zero (L i) (L j) (hCross i j hij)
      (stdOrthonormalBasis ℂ (L i) a) (stdOrthonormalBasis ℂ (L i) b)
      (stdOrthonormalBasis ℂ (L j) p) (stdOrthonormalBasis ℂ (L j) q)
  let R (a b : J) := a=b ∨ gramSubspaceAreNeighbors (L a) (L b)
  have symm : Symmetric R := by
    intro a b hab
    rcases hab with h|⟨x,hx,y,hy,h⟩
    · exact Or.inl h.symm
    · refine Or.inr ⟨y,hy,x,hx,?_⟩
      intro H
      exact h (by rw [←inner_conj_symm,H,map_zero])
  have H := saturated_exterior_nonorthogonal_graph_reachable n c hON hDet
    (by simpa [I,n] using hCount) R symm pos (fun a b h a' b' => by
      let x := stdOrthonormalBasis ℂ (L a) a'
      let y := stdOrthonormalBasis ℂ (L b) b'
      rw [show coordinateHermitianPairing (c a a') (c b b') = _ from hp _ _]
      exact Classical.byContradiction (fun hh => h (Or.inr ⟨x,x.2,y,y.2,hh⟩))) i j
  induction H with
  | refl => exact Relation.ReflTransGen.refl
  | tail p q ih =>
    rcases q with rfl|h
    · exact ih
    · rename_i a b
      by_cases hab : a=b
      · subst b
        exact ih
      · exact ih.tail ⟨hab,h⟩
#print axioms actual_wedge_saturation_gram_neighbors_connected
end PPTRank
