import Suite.RankV10LinearBinaryPencilBasis
import Suite.RankV10ProductZeroDifferential
import Mathlib.LinearAlgebra.Quotient.Basic

open scoped Matrix InnerProductSpace Polynomial
namespace PPTRank
set_option maxHeartbeats 2700000

/-- Restricted normal pencil after projecting and quotienting the
old first direction's image. -/
def projectedComponentNormalPencil
    {A B E F : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Q : E →ₗ[ℂ] F) (x : A) :
    A →ₗ[ℂ] LinearMap.ker (C x) →ₗ[ℂ] (F ⧸ LinearMap.range (Q.comp (C x))) :=
  (((LinearMap.range (Q.comp (C x))).mkQ.comp Q).compRight).comp
    ((LinearMap.domRestrict' (LinearMap.ker (C x))).comp C)

/-- The literal first-order normal pencil of an old component after a
normal-preserving n+1-dimensional projection has independent signed
maximal-minor coefficients. This proves the linear leading-form input
to the local determinant-ideal multiplicity via the actual projected
crossed Gram geometry. -/
theorem projected_old_component_leading_pencil_has_cofactor_basis
    {A B E E' F : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (Q : E →ₗ[ℂ] F) (hF : Module.finrank ℂ F = Module.finrank ℂ B + 1)
    (e : Basis (Fin 3) ℂ A)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hBi : LinearMap.ker (C (e 0)) ≠ ⊥)
    (hKeep : ∀ y, y ≠ 0 → C (e 0) y = 0 →
      Disjoint (LinearMap.ker Q) (LinearMap.range (productBilinearDifferential C (e 0) y))) :
    let Bi := LinearMap.ker (C (e 0))
    let R := LinearMap.range (Q.comp (C (e 0)))
    let k := Module.finrank ℂ Bi
    let P := projectedComponentNormalPencil C Q (e 0)
    ∃ (b : Basis (Fin k) ℂ Bi) (f : Basis (Fin (k+1)) ℂ (F ⧸ R)),
      let v := signedTallMaximalMinors
        (affinePolynomialPencil (LinearMap.toMatrix b f (P (e 2))) (LinearMap.toMatrix b f (P (e 1))))
      LinearIndependent ℂ (fun i j : Fin (k+1) => (v j).coeff i) := by
  classical
  dsimp only
  let x := e 0
  let Bi := LinearMap.ker (C x)
  let R := LinearMap.range (Q.comp (C x))
  let k := Module.finrank ℂ Bi
  let P := projectedComponentNormalPencil C Q x
  have hA : Module.finrank ℂ A = 3 := by simpa using Module.finrank_eq_card_basis e
  have kern (y : Bi) (hy : (y:B) ≠ 0) :
      LinearMap.ker (C.flip (y:B)) = Submodule.span ℂ {x} := by
    let X := Submodule.span ℂ {x}
    let K := LinearMap.ker (C.flip (y:B))
    have hK := first_zero_fiber_at_most_line_in_dimension_three C hA htwo y hy
    have hX : Module.finrank ℂ X = 1 := finrank_span_singleton (e.ne_zero 0)
    have hle : X ≤ K := by
      apply Submodule.span_le.mpr
      intro a ha
      have he : a = x := ha
      subst a
      exact y.2
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (hX ▸ hK))).symm
  have noLoss (a : A) (y : Bi) (hy : (y:B) ≠ 0)
      (z : B) (he : Q (C a y) = Q (C x z)) : C a y = C x z := by
    have hw : C a y - C x z ∈ LinearMap.range (productBilinearDifferential C x y) := by
      refine ⟨(a,-z),?_⟩
      change C a y + C x (-z) = C a y - C x z
      rw [map_neg,sub_eq_add_neg]
    have hk : C a y - C x z ∈ LinearMap.ker Q := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp (hKeep y hy y.2) _ hk hw)
  have hInj (a : A) (ha : a ∉ Submodule.span ℂ {x}) : Function.Injective (P a) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro y hy
    apply Subtype.ext
    apply Classical.byContradiction
    intro hy0
    have hqy : Q (C a y) ∈ R := (Submodule.Quotient.mk_eq_zero R).mp hy
    obtain ⟨z,hz⟩ := hqy
    have he := noLoss a y hy0 z hz.symm
    have ho := (orthog_of_product_zero g (show C x y = 0 from y.2) a z).1
    rw [←he] at ho
    have hzero := (@inner_self_eq_zero ℂ _ _ _ _).mp ho
    exact ha (kern y hy0 ▸ (show a ∈ LinearMap.ker (C.flip (y:B)) from hzero))
  have hnline (r : ℂ) : e 2 + r • e 1 ∉ Submodule.span ℂ {x} := by
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have hh := congrArg (fun a => e.repr a 2) hc
    simp [x,map_add,map_smul] at hh
  have hline : e 1 ∉ Submodule.span ℂ {x} := by
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have hh := congrArg (fun a => e.repr a 1) hc
    simp [x,map_smul] at hh
  have hFinite (r : ℂ) : Function.Injective (P (e 2) + r • P (e 1)) := by
    rw [←map_smul,←map_add]
    exact hInj _ (hnline r)
  have hInf : Function.Injective (P (e 1)) := hInj _ hline
  have hRK : LinearMap.ker (Q.comp (C x)) = Bi := by
    obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBi
    let y' : Bi := ⟨y,hy⟩
    ext z
    constructor
    · intro hz
      have he := noLoss 0 y' hy0 z (by
        change Q (C 0 y) = Q (C x z)
        simp only [map_zero,LinearMap.zero_apply]
        exact (LinearMap.mem_ker.mp hz).symm)
      exact LinearMap.mem_ker.mpr (by simpa only [map_zero,LinearMap.zero_apply] using he.symm)
    · intro hz
      exact LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero])
  have hD : Module.finrank ℂ (F ⧸ R) = k+1 := by
    have hh := (Q.comp (C x)).finrank_range_add_finrank_ker
    rw [hRK] at hh
    have hq := Submodule.finrank_quotient_add_finrank R
    change Module.finrank ℂ R + k = Module.finrank ℂ B at hh
    omega
  let b := Module.finBasis ℂ Bi
  let f := Module.finBasisOfFinrankEq ℂ (F ⧸ R) hD
  exact ⟨b,f,injective_linear_binary_pencil_has_cofactor_basis b f _ _ hFinite hInf⟩

#print axioms projected_old_component_leading_pencil_has_cofactor_basis
end PPTRank
