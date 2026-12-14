import Suite.RankV10GramActualWedgeResolution
import Suite.RankV10ContractedWedgeDiagonalOrthogonality
import Suite.RankV10OrthogonalizedGramConnectorIncidence
import Suite.RankV10OrthogonalizedIncidenceWedgeScale
import Suite.RankV10ActualSkewConnectorCross
namespace PPTRank
open scoped InnerProductSpace BigOperators
open Matrix
set_option maxHeartbeats 4700000
/-- Actual diagonal normal-incidence orthogonality from the literal
exterior resolution. Nonzero coefficient for the prescribed common
neighbor is obtained from actual projection witnesses. -/
theorem actual_skew_common_neighbor_diagonal_orthogonality
    {E J K : Type*} [Fintype J] [Fintype K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E) (U V : Submodule ℂ E)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ E).choose 2)
    (f : K ↪ J) (a b : K → E)
    (ha : ∀ k,a k∈L (f k)) (hb : ∀ k,b k∈L (f k))
    (hA : ∀ k,⟪a k,a k⟫_ℂ=1) (hB : ∀ k,⟪b k,b k⟫_ℂ=1)
    (hIndA : ∀ k,a k-⟪b k,a k⟫_ℂ • b k≠0)
    (hIndB : ∀ k,b k-⟪a k,b k⟫_ℂ • a k≠0)
    (hU : ∀ k, projectedGramSubspace (L (f k)) U≤Submodule.span ℂ ({a k}:Set E))
    (hV : ∀ k, projectedGramSubspace (L (f k)) V≤Submodule.span ℂ ({b k}:Set E))
    (hOther : ∀ j, j∉Set.range f → ∀ x∈U, ∀ y∈V,
      (L j).orthogonalProjection x=0 ∨ (L j).orthogonalProjection y=0)
    (hVU : ∀ y∈V, ∀ x∈U, ⟪y,x⟫_ℂ=0)
    (hOff : ∀ k l, k≠l →
      ⟪b k-⟪a k,b k⟫_ℂ • a k,a l-⟪b l,a l⟫_ℂ • b l⟫_ℂ=0)
    (hNonzero : ∀ k, ∃ x∈U, ∃ y∈V, (L (f k)).orthogonalProjection x≠0 ∧
      (L (f k)).orthogonalProjection y≠0) :
    ∀ k, ⟪a k,b k⟫_ℂ=0 := by
  classical
  let d := stdOrthonormalBasis ℂ E
  let C (x : E) (i : Fin (Module.finrank ℂ E)) := d.repr x i
  have hPair (x y : E) : coordinateHermitianPairing (C x) (C y)=⟪x,y⟫_ℂ := by
    unfold C
    rw [←d.repr.inner_map_map x y,EuclideanSpace.inner_eq_star_dotProduct]
    unfold coordinateHermitianPairing dotProduct
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  let A (k : K) := a k-⟪b k,a k⟫_ℂ • b k
  let B (k : K) := b k-⟪a k,b k⟫_ℂ • a k
  let m (k : K) := 1-⟪b k,a k⟫_ℂ*⟪a k,b k⟫_ℂ
  have haL (k : K) : A k∈L (f k) := (L (f k)).sub_mem (ha k) ((L (f k)).smul_mem _ (hb k))
  have hbL (k : K) : B k∈L (f k) := (L (f k)).sub_mem (hb k) ((L (f k)).smul_mem _ (ha k))
  have hAb (k : K) : ⟪A k,b k⟫_ℂ=0 := by
    have H : ⟪b k,A k⟫_ℂ=0 := by simp [A,inner_sub_right,inner_smul_right,hB]
    rw [←inner_conj_symm,H,map_zero]
  have hBa (k : K) : ⟪B k,a k⟫_ℂ=0 := by
    have H : ⟪a k,B k⟫_ℂ=0 := by simp [B,inner_sub_right,inner_smul_right,hA]
    rw [←inner_conj_symm,H,map_zero]
  have hm (k : K) : m k≠0 :=
    orthogonalized_incidence_wedge_scale_ne_zero _ _ (hA k) (hB k) (hIndA k)
  intro k
  obtain ⟨x,hx,y,hy,hxk,hyk⟩ := hNonzero k
  let R (j : J) (x : E) : E := (L j).orthogonalProjection x
  have hScalarX (l : K) : ∃ s : ℂ, s • a l=R (f l) x :=
    Submodule.mem_span_singleton.mp (hU l ⟨x,hx,rfl⟩)
  have hScalarY (l : K) : ∃ t : ℂ, t • b l=R (f l) y :=
    Submodule.mem_span_singleton.mp (hV l ⟨y,hy,rfl⟩)
  choose s hs using hScalarX
  choose t ht using hScalarY
  have hsk : s k≠0 := by
    intro H
    apply hxk
    apply Subtype.ext
    simpa [R,H] using (hs k).symm
  have htk : t k≠0 := by
    intro H
    apply hyk
    apply Subtype.ext
    simpa [R,H] using (ht k).symm
  let z (l : K) := (s l*t l)/(m l)
  have hzk : z k≠0 := div_ne_zero (mul_ne_zero hsk htk) (hm k)
  have hw₀ : coordinateWedge (C x) (C y)=∑ j, coordinateWedge (C (R j x)) (C (R j y)) :=
    gram_actual_wedge_resolution_by_projected_vectors L hCross hCount x y
  let W (j : J) := coordinateWedge (C (R j x)) (C (R j y))
  have hw₁ : coordinateWedge (C x) (C y)=∑ l, W (f l) := by
    rw [hw₀]
    change (∑ j,W j)=∑ l,W (f l)
    rw [←Finset.sum_image (fun a _ b _ h => f.injective h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hJ : j∉Set.range f := fun ⟨l,hl⟩ => hj (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,hl⟩)
    rcases hOther j hJ x hx y hy with hx|hy
    · have H : R j x=0 := congrArg Subtype.val hx
      funext uv
      simp [W,H,C,coordinateWedge]
    · have H : R j y=0 := congrArg Subtype.val hy
      funext uv
      simp [W,H,C,coordinateWedge]
  have hw : coordinateWedge (C x) (C y)=∑ l,z l • coordinateWedge (C (A l)) (C (B l)) := by
    rw [hw₁]
    apply Finset.sum_congr rfl
    intro l _
    have hA' : C (A l)=C (a l)-⟪b l,a l⟫_ℂ • C (b l) := by
      funext i
      simp [A,C]
    have hB' : C (B l)=C (b l)-⟪a l,b l⟫_ℂ • C (a l) := by
      funext i
      simp [B,C]
    dsimp only [W]
    rw [hA',hB',coordinate_orthogonalized_wedge_scale,←hs,←ht,smul_smul]
    have hZm : z l*m l=s l*t l := div_mul_cancel₀ _ (hm l)
    change coordinateWedge (C (s l • a l)) (C (t l • b l)) =
      (z l*m l) • coordinateWedge (C (a l)) (C (b l))
    rw [hZm]
    funext uv
    simp only [coordinateWedge,C,map_smul,PiLp.smul_apply,smul_eq_mul,Pi.smul_apply]
    ring
  have H := contracted_wedge_resolution_forces_diagonal_cross_orthogonality
    (C x) (C y) (fun l => C (A l)) (fun l => C (B l)) z k hw
    (by rw [hPair]; exact hVU y hy x hx)
    (fun l => by
      rw [hPair,←inner_conj_symm,projected_incidence_orthogonality_extends_to_neighbor _ _ _ _
        (haL l) (hV l) (hAb l) _ hy,map_zero])
    (by
      rw [hPair]
      exact projected_incidence_orthogonality_extends_to_neighbor _ _ _ _ (hbL k) (hU k) (hBa k) _ hx)
    (fun l hl => by rw [hPair]; exact hOff k l (Ne.symm hl)) hzk
    (by
      rw [hPair]
      exact orthogonalized_connector_pairing_nonzero_of_actual_projection _
        y _ _ (ha k) (hb k) (hA k) (hIndB k) (t k) htk (ht k).symm)
  rw [hPair] at H
  have hh : ⟪A k,B k⟫_ℂ=0 := by rw [←inner_conj_symm,H,map_zero]
  exact orthogonalized_gram_incidence_pair_orthogonal_only_if_original _ _
    (hB k) (hIndA k) hh
#print axioms actual_skew_common_neighbor_diagonal_orthogonality
end PPTRank
