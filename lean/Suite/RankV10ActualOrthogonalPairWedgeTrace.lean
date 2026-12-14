import Suite.RankV10GramActualWedgeResolution
import Suite.RankV10GramRankOneCrossSquareTrace
namespace PPTRank
open scoped InnerProductSpace BigOperators
open Matrix
set_option maxHeartbeats 4200000
/-- The literal exterior trace identity on U∧V. Once actual common
neighbors have orthogonal incidence directions, the trace is the
sum of their actual products of reverse squared projection lengths. -/
theorem actual_orthogonal_pair_wedge_trace_in_common_neighbor_axes
    {E J K : Type*} [Fintype J] [Fintype K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E) (U V : Submodule ℂ E)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ E).choose 2)
    (f : K ↪ J) (a b : K → E)
    (ha : ∀ k,a k∈L (f k)) (hb : ∀ k,b k∈L (f k))
    (hA : ∀ k,‖a k‖=1) (hB : ∀ k,‖b k‖=1)
    (hAB : ∀ k,⟪a k,b k⟫_ℂ=0)
    (hU : ∀ k x, x∈U → ((L (f k)).orthogonalProjection x:E)∈Submodule.span ℂ ({a k}:Set E))
    (hV : ∀ k y, y∈V → ((L (f k)).orthogonalProjection y:E)∈Submodule.span ℂ ({b k}:Set E))
    (hOther : ∀ j, j∉Set.range f → ∀ x∈U, ∀ y∈V,
      (L j).orthogonalProjection x=0 ∨ (L j).orthogonalProjection y=0)
    (hUV : ∀ x∈U, ∀ y∈V, ⟪x,y⟫_ℂ=0) :
    ((Module.finrank ℂ U:ℝ)*(Module.finrank ℂ V:ℝ)) =
      ∑ k, ‖U.orthogonalProjection (a k)‖^2 * ‖V.orthogonalProjection (b k)‖^2 := by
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
  let R (j : J) (x : E) : E := (L j).orthogonalProjection x
  have hProj (j : J) (x y : E) : ⟪x,R j y⟫_ℂ=⟪R j x,R j y⟫_ℂ := by
    have H := (L j).orthogonalProjection_inner_eq_zero x (R j y) ((L j).orthogonalProjection y).2
    rwa [inner_sub_left,sub_eq_zero] at H
  have hInner (k : K) (x y : E) (hx : x∈U) (hy : y∈V) : ⟪R (f k) x,R (f k) y⟫_ℂ=0 := by
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (hU k x hx)
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (hV k y hy)
    change s • a k=R (f k) x at hs
    change t • b k=R (f k) y at ht
    rw [←hs,←ht,inner_smul_left,inner_smul_right,hAB,mul_zero,mul_zero]
  let eU := stdOrthonormalBasis ℂ U
  let eV := stdOrthonormalBasis ℂ V
  have hPoint (i : Fin (Module.finrank ℂ U)) (j : Fin (Module.finrank ℂ V)) :
      (1:ℝ)=∑ k, ‖(L (f k)).orthogonalProjection (eU i:E)‖^2 *
        ‖(L (f k)).orthogonalProjection (eV j:E)‖^2 := by
    let x : E := eU i
    let y : E := eV j
    let w := coordinateWedge (C x) (C y)
    let g (j : J) := coordinateWedge (C (R j x)) (C (R j y))
    have hW : w=∑ j,g j := gram_actual_wedge_resolution_by_projected_vectors L hCross hCount x y
    have hW' : w=∑ k,g (f k) := by
      rw [hW,←Finset.sum_image (fun a _ b _ h => f.injective h)]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j' _ hj
      have hJ : j'∉Set.range f := fun ⟨k,hk⟩ => hj (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk⟩)
      rcases hOther j' hJ x (eU i).2 y (eV j).2 with hx|hy
      · have H : R j' x=0 := congrArg Subtype.val hx
        funext uv
        simp [g,H,C,coordinateWedge]
      · have H : R j' y=0 := congrArg Subtype.val hy
        funext uv
        simp [g,H,C,coordinateWedge]
    let B : (Fin (Module.finrank ℂ E) × Fin (Module.finrank ℂ E) → ℂ) →ₗ[ℂ] ℂ := {
      toFun := coordinateHermitianPairing w
      map_add' := by intro x y; simp [coordinateHermitianPairing,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [coordinateHermitianPairing,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring }
    have H := congrArg B hW'
    rw [map_sum] at H
    have hxx : ⟪x,x⟫_ℂ=1 := by
      rw [inner_self_eq_norm_sq_to_K,show ‖x‖=1 from eU.orthonormal.norm_eq_one i]
      norm_num
    have hyy : ⟪y,y⟫_ℂ=1 := by
      rw [inner_self_eq_norm_sq_to_K,show ‖y‖=1 from eV.orthonormal.norm_eq_one j]
      norm_num
    have hWnorm : B w=2 := by
      change coordinateHermitianPairing w w=2
      rw [show w=coordinateWedge (C x) (C y) from rfl,
        coordinate_wedge_pairing_is_twice_cross_determinant,hPair,hPair,hPair,hPair,
        hxx,hyy,hUV x (eU i).2 y (eV j).2]
      ring
    have hBk (k : K) : B (g (f k))=2*((‖(L (f k)).orthogonalProjection x‖^2 *
        ‖(L (f k)).orthogonalProjection y‖^2:ℝ):ℂ) := by
      change coordinateHermitianPairing w (g (f k))=_
      rw [show w=coordinateWedge (C x) (C y) from rfl,
        show g (f k)=coordinateWedge (C (R (f k) x)) (C (R (f k) y)) from rfl,
        coordinate_wedge_pairing_is_twice_cross_determinant,hPair,hPair,hPair,hPair,
        hProj (f k) x x,hProj (f k) y y,hProj (f k) x y,hInner k x y (eU i).2 (eV j).2,
        inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,Complex.ofReal_mul]
      simp [R]
    simp only [hWnorm,hBk,←Finset.mul_sum] at H
    have G : (1:ℂ)=∑ k, ((‖(L (f k)).orthogonalProjection x‖^2 *
        ‖(L (f k)).orthogonalProjection y‖^2:ℝ):ℂ) :=
      mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) ((mul_one _).trans H)
    exact_mod_cast G
  calc
    _ = ∑ i : Fin (Module.finrank ℂ U), ∑ j : Fin (Module.finrank ℂ V), (1:ℝ) := by simp
    _ = ∑ i : Fin (Module.finrank ℂ U), ∑ j : Fin (Module.finrank ℂ V), ∑ k,
        ‖(L (f k)).orthogonalProjection (eU i:E)‖^2*
        ‖(L (f k)).orthogonalProjection (eV j:E)‖^2 := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hPoint i j))
    _ = _ := by
      rw [show (∑ i : Fin (Module.finrank ℂ U), ∑ j : Fin (Module.finrank ℂ V), ∑ k,
        ‖(L (f k)).orthogonalProjection (eU i:E)‖^2*
        ‖(L (f k)).orthogonalProjection (eV j:E)‖^2) =
        ∑ k, ∑ i : Fin (Module.finrank ℂ U), ∑ j : Fin (Module.finrank ℂ V),
        ‖(L (f k)).orthogonalProjection (eU i:E)‖^2*
        ‖(L (f k)).orthogonalProjection (eV j:E)‖^2 from by
          simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=(Finset.univ : Finset K))]]
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [←Finset.mul_sum,←Finset.sum_mul]
      rw [(gram_rank_one_cross_projection_square_trace U (L (f k)) (a k) (ha k) (hA k) (hU k)).2,
        (gram_rank_one_cross_projection_square_trace V (L (f k)) (b k) (hb k) (hB k) (hV k)).2]
#print axioms actual_orthogonal_pair_wedge_trace_in_common_neighbor_axes
end PPTRank
