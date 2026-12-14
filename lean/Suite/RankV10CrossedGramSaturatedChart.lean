import Suite.RankV10CrossedGramExactConservation
import Suite.RankV10ExtraZeroPreservesLine

namespace PPTRank
open MvPolynomial
open scoped Matrix InnerProductSpace BigOperators
set_option maxHeartbeats 2700000

/-- Once the original list saturates the exact sum, every projection
preserving the old normals and the line at infinity has no additional
affine zero. No assumption on clean multiplicity of new points is needed. -/
theorem projected_saturated_chart_excludes_extra_zero
    {A B E F : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E)
    (Q : E →ₗ[ℂ] F) (hF : Module.finrank ℂ F = Module.finrank ℂ B+1)
    (hn : 0 < Module.finrank ℂ B)
    (L : A →ₗ[ℂ] ℂ) (a₀ : A) (d : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker L)
    (t : Finset (Fin 2 → ℂ))
    (hInf : ∀ a b, a ≠ 0 → b ≠ 0 → L a=0 → Q (C a b) ≠ 0)
    (hOld : ∀ x ∈ t, ∃ y, y ≠ 0 ∧ C (a₀+(d x : A)) y = 0)
    (hKeep : ∀ x ∈ t, ∀ y, y ≠ 0 → C (a₀+(d x : A)) y = 0 →
      Disjoint (LinearMap.ker Q) (LinearMap.range
        (productBilinearDifferential C (a₀+(d x : A)) y)))
    (hSum : (∑ x : t, (Module.finrank ℂ (LinearMap.ker (C (a₀+(d x.1 : A))))+1).choose 2) =
      (Module.finrank ℂ B+1).choose 2) :
    ∀ x, (∃ y, y ≠ 0 ∧ Q (C (a₀+(d x : A)) y) = 0) → x ∈ t := by
  classical
  let n := Module.finrank ℂ B
  let b := Module.finBasis ℂ B
  let f := Module.finBasisOfFinrankEq ℂ F hF
  let T := Q.comp (C a₀)
  let U := Q.comp (C (d (Pi.single 0 1) : A))
  let V := Q.comp (C (d (Pi.single 1 1) : A))
  let P := chartHomogeneousPencil b f T U V
  let I := signedMaximalMinorIdeal (P.map dehomAtOne)
  let X : t → Fin 2 → ℂ := Subtype.val
  have hTx (x : Fin 2 → ℂ) : Q.comp (C (a₀+(d x : A))) = T+x 0 • U+x 1 • V := by
    apply LinearMap.ext
    intro y
    rw [affine_chart_direction_coordinates L d x]
    simp [T,U,V,map_add,map_smul]
    abel
  have hPinf := chart_at_infinity_injective_implies_minor_nonzero b f T U V
    (chart_line_maps_are_injective C Q L d hInf)
  have hPdeg := chart_homogeneous_pencil_degree b f T U V
  have hI : Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) = (n+1).choose 2 := by
    change Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ signedMaximalMinorIdeal (P.map dehomAtOne)) = _
    rw [← map_signed_maximal_minor_ideal]
    exact affine_determinantal_total_length P hPdeg hPinf
  letI : FiniteDimensional ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) :=
    Module.finite_of_finrank_pos (by rw [hI]; exact Nat.choose_pos (by dsimp [n]; omega))
  let k (x : t) := Module.finrank ℂ (LinearMap.ker (((P.map dehomAtOne).map (eval (X x))).mulVecLin))
  have hKold (x : t) : LinearMap.ker (C (a₀+(d x.1 : A))) ≠ ⊥ := by
    obtain ⟨y,hy,h⟩ := hOld x x.2
    intro he
    have H : y ∈ LinearMap.ker (C (a₀+(d x.1 : A))) := h
    rw [he,Submodule.mem_bot] at H
    exact hy H
  have hK (x : t) : k x = Module.finrank ℂ (LinearMap.ker (C (a₀+(d x.1 : A)))) := by
    obtain ⟨y,hy,h⟩ := hOld x x.2
    have he := projected_slice_retains_old_kernel C Q (a₀+(d x.1 : A)) y h (hKeep x x.2 y hy h)
    dsimp only [k,P,X]
    rw [chart_homogeneous_pencil_dehomogenizes,affine_coordinate_pencil_evaluates_to_slice,
      ← actual_slice_nullity_eq_matrix_nullity,← hTx,he]
  have hpos (x : t) : 0 < k x := by
    rw [hK]
    exact Nat.pos_of_ne_zero (fun hw => hKold x (Submodule.finrank_eq_zero.mp hw))
  have hsat : Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) = (∑ x : t, (k x+1).choose 2) := by
    rw [hI]
    simp_rw [hK]
    exact hSum.symm
  have hsub := saturated_jet_budget_excludes_other_affine_zero X Subtype.val_injective k hpos I
    (fun x => maximal_minor_ideal_le_affine_point_power_of_kernel (P.map dehomAtOne) (X x)) hsat
  intro x hx
  change (∃ y, y ≠ 0 ∧ (Q.comp (C (a₀+(d x : A)))) y = 0) at hx
  rw [hTx] at hx
  have hx' := (affine_coordinate_pencil_zero_locus_iff_has_nonzero_slice_kernel b f T U V x).mpr hx
  have hx'' : x ∈ zeroLocus I := by
    change x ∈ zeroLocus (signedMaximalMinorIdeal (P.map dehomAtOne))
    simpa only [P,chart_homogeneous_pencil_dehomogenizes] using hx'
  obtain ⟨z,hz⟩ := hsub hx''
  simpa only [← hz] using z.2

#print axioms projected_saturated_chart_excludes_extra_zero
end PPTRank
