import Suite.RankV10ActualExteriorPartition
import Suite.RankV10CrossedGramOldConservationAndDifferential

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2700000

/-- The source exterior partition for an actual rank-(n+1) three by n
crossed-Gram configuration, without assuming the component count or
cross-projection ranks. The precise skew coordinate basis is built
from actual product-zero image spaces of a realized chart. -/
theorem crossed_gram_actual_old_zero_exterior_square_partition
    {A B E E' : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (hA : Module.finrank ℂ A = 3)
    (hE : Module.finrank ℂ E = Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ (L : A →ₗ[ℂ] ℂ) (a₀ : A) (d : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker L)
      (t : Finset (Fin 2 → ℂ)),
      (∀ x, x ∈ t ↔ ∃ y, y ≠ 0 ∧ C (a₀+(d x : A)) y = 0) ∧
      let S (x : t) := gramSpan C ⊤ (LinearMap.ker (C (a₀+(d x.1 : A))))
      let n (i : t) := Module.finrank ℂ (S i)
      let P := Σ i, UpperPair (Fin (n i))
      let I := Fin (Module.finrank ℂ E)
      let c (i : t) (a : Fin (n i)) : I → ℂ := fun k =>
        (stdOrthonormalBasis ℂ E).repr ((stdOrthonormalBasis ℂ (S i) a : S i):E) k
      let w (p : P) : skewCoordinateSubspace I :=
        ⟨coordinateWedge (c p.1 p.2.1.1) (c p.1 p.2.1.2),coordinate_wedge_mem_skew _ _⟩
      LinearIndependent ℂ w ∧ Submodule.span ℂ (Set.range w) = ⊤ := by
  classical
  obtain ⟨L,a₀,d,t,hL,hInf,hX,hSum⟩ := actual_old_crossed_gram_chart_has_exact_multiplicity C Cp g hA hE htwo
  refine ⟨L,a₀,d,t,hX,?_⟩
  dsimp only
  let γ (x : t) : A := a₀+(d x.1 : A)
  let S (x : t) := gramSpan C ⊤ (LinearMap.ker (C (γ x)))
  have hN (x : t) : L (γ x)=1 := by
    change L (a₀+(d x.1 : A))=1
    rw [map_add,hL,show L (d x.1 : A)=0 from (d x.1).2,add_zero]
  have hNe (x : t) : γ x ≠ 0 := by
    intro he
    have H := hN x
    rw [he,map_zero] at H
    exact zero_ne_one H
  have hK (x : t) : LinearMap.ker (C (γ x)) ≠ ⊥ := by
    obtain ⟨y,hy,h⟩ := (hX x).mp x.2
    intro H
    have hk : y ∈ LinearMap.ker (C (γ x)) := h
    rw [H,Submodule.mem_bot] at hk
    exact hy hk
  have hDist (i j : t) (h : i ≠ j) :
      Submodule.span ℂ {γ i} ≠ Submodule.span ℂ {γ j} := by
    intro he
    have hz := (he.symm ▸ Submodule.mem_span_singleton_self (γ j) :
      γ j ∈ Submodule.span ℂ {γ i})
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hz
    have hrr : r = 1 := by
      have H := congrArg (fun v : A => L v) hr
      change L (r • γ i) = L (γ j) at H
      rwa [map_smul,hN,hN,smul_eq_mul,mul_one] at H
    apply h
    rw [hrr,one_smul] at hr
    apply Subtype.ext
    exact d.injective (Subtype.ext (add_left_cancel hr))
  have hS (i : t) : Module.finrank ℂ (S i) =
      Module.finrank ℂ (LinearMap.ker (C (γ i)))+1 := by
    obtain ⟨e,he,_,_⟩ := affine_chart_has_basis_at_each_point hA L a₀ hL d i.1
    have hki : LinearMap.ker (C (e 0)) ≠ ⊥ := he ▸ hK i
    have H := three_by_n_zero_component_image_dimension C Cp g e hE htwo hki
    rwa [he] at H
  have hProj (i j : t) (hij : i ≠ j) :
      Module.finrank ℂ (LinearMap.range ((S j).orthogonalProjection.toLinearMap.comp (S i).subtype)) ≤ 1 := by
    obtain ⟨e,he,_,_⟩ := affine_chart_has_basis_at_each_point hA L a₀ hL d i.1
    have hk : LinearMap.ker (C (e 0)) ≠ ⊥ := he ▸ hK i
    have hd : Submodule.span ℂ {e 0} ≠ Submodule.span ℂ {γ j} := he ▸ hDist i j hij
    have H := three_by_n_distinct_component_projection_rank_le_one C Cp g e (γ j) (hNe j) hd hE htwo hk
    dsimp only at H
    rwa [he] at H
  apply gram_subspace_exterior_square_partition S hProj
  simp_rw [hS,hE]
  exact hSum

#print axioms crossed_gram_actual_old_zero_exterior_square_partition
end PPTRank
