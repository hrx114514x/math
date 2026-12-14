import Suite.RankV10ProjectedOldAffineCleanLayer
import Suite.RankV10ActualHomogeneousChart
import Suite.RankV10ActualAffinePencilZeroLocus
import Suite.RankV10PencilExactConservation

namespace PPTRank
open MvPolynomial
open scoped Matrix InnerProductSpace BigOperators
set_option maxHeartbeats 2700000

/-- Nonzero homogeneous combinations of the literal chart directions
are exactly nonzero vectors in the retained line at infinity. -/
theorem chart_line_maps_are_injective
    {A B E F : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Q : E →ₗ[ℂ] F)
    (L : A →ₗ[ℂ] ℂ) (d : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker L)
    (hInf : ∀ a b, a ≠ 0 → b ≠ 0 → L a=0 → Q (C a b) ≠ 0) :
    ∀ r s : ℂ, (r ≠ 0 ∨ s ≠ 0) →
      Function.Injective (r • Q.comp (C (d (Pi.single 0 1) : A)) +
        s • Q.comp (C (d (Pi.single 1 1) : A))) := by
  classical
  intro r s hrs
  let z : Fin 2 → ℂ := r • (Pi.single 0 1 : Fin 2 → ℂ) + s • (Pi.single 1 1 : Fin 2 → ℂ)
  have hz : z ≠ 0 := by
    intro H
    have h₀ := congrFun H 0
    have h₁ := congrFun H 1
    simp [z,Pi.single_apply] at h₀ h₁
    exact hrs.elim (fun h => h h₀) (fun h => h h₁)
  have hzA : (d z : A) ≠ 0 := by
    intro h
    apply hz
    apply d.injective
    apply Subtype.ext
    simpa using h
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro y hy
  by_contra hne
  apply hInf (d z) y hzA hne (d z).2
  simpa [z,map_add,map_smul] using hy

/-- Actual conservation for an old crossed-Gram configuration in
its real affine chart. The local-order hypothesis of the generic
determinantal theorem is discharged from the original Gram condition.
Taking Q=id supplies the old exact conservation theorem without
assuming its sum of multiplicities. -/
theorem crossed_gram_affine_clean_configuration_conserves_nullities
    {A B E E' F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (hA : Module.finrank ℂ A = 3)
    (Q : E →ₗ[ℂ] F) (hF : Module.finrank ℂ F = Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (L : A →ₗ[ℂ] ℂ) (a₀ : A) (hL : L a₀ = 1)
    (d : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker L) (t : Finset (Fin 2 → ℂ))
    (hInf : ∀ a b, a ≠ 0 → b ≠ 0 → L a=0 → Q (C a b) ≠ 0)
    (hOld : ∀ x ∈ t, ∃ y, y ≠ 0 ∧ C (a₀+(d x : A)) y = 0)
    (hQzero : ∀ x, (∃ y, y ≠ 0 ∧ Q (C (a₀+(d x : A)) y) = 0) → x ∈ t)
    (hKeep : ∀ x ∈ t, ∀ y, y ≠ 0 → C (a₀+(d x : A)) y = 0 →
      Disjoint (LinearMap.ker Q) (LinearMap.range
        (productBilinearDifferential C (a₀+(d x : A)) y))) :
    (∑ x : t, (Module.finrank ℂ (LinearMap.ker (C (a₀+(d x.1 : A))))+1).choose 2) =
      (Module.finrank ℂ B+1).choose 2 := by
  classical
  let n := Module.finrank ℂ B
  let b := Module.finBasis ℂ B
  let f := Module.finBasisOfFinrankEq ℂ F hF
  let T := Q.comp (C a₀)
  let U := Q.comp (C (d (Pi.single 0 1) : A))
  let V := Q.comp (C (d (Pi.single 1 1) : A))
  let P := chartHomogeneousPencil b f T U V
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
  have hXzero : zeroLocus (signedMaximalMinorIdeal (P.map dehomAtOne)) ⊆ Set.range X := by
    intro x hx
    have hx' : x ∈ zeroLocus (signedMaximalMinorIdeal (affineCoordinatePencil b f T U V)) := by
      simpa only [P,chart_homogeneous_pencil_dehomogenizes] using hx
    have h := (affine_coordinate_pencil_zero_locus_iff_has_nonzero_slice_kernel b f T U V x).mp hx'
    rw [←hTx] at h
    exact ⟨⟨x,hQzero x h⟩,rfl⟩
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
  have hLead (x : t) : (affineJetPointIdeal (X x))^(k x) ≤ signedMaximalMinorIdeal (P.map dehomAtOne) ⊔
      (affineJetPointIdeal (X x))^(k x+1) := by
    have h := crossed_gram_old_affine_zero_has_actual_clean_layer C Cp g hA Q hF htwo L a₀ hL d
      x (hKold x) (hKeep x x.2)
    have he := hK x
    obtain ⟨y,hy,hy'⟩ := hOld x x.2
    have hl := projected_slice_retains_old_kernel C Q (a₀+(d x.1 : A)) y hy' (hKeep x x.2 y hy hy')
    dsimp only at h
    rw [hl,← he] at h
    simpa only [P,X,chart_homogeneous_pencil_dehomogenizes] using h
  have H := actual_affine_pencil_conservation_of_clean_leading_layers P hPdeg hPinf X
    Subtype.val_injective hXzero hpos hLead
  change (∑ x : t, (k x+1).choose 2) = _ at H
  simp_rw [hK] at H
  exact H

#print axioms chart_line_maps_are_injective
#print axioms crossed_gram_affine_clean_configuration_conserves_nullities
end PPTRank
