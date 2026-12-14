import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
namespace PPTRank
/-- Split the extra equations from genuinely independent normal
coordinates by an invertible local row shear. -/
def equationRowShear {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : M→ₗ[R] N) : (M×N)≃ₗ[R] (M×N) where
  toFun p := (p.1,p.2-g p.1)
  invFun p := (p.1,p.2+g p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp <;> abel
  map_smul' r p := by ext <;> simp [smul_sub]

theorem equation_row_change_reduces_normal_plus_redundant_coordinates
    {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (A : M≃ₗ[R] M) (B : M→ₗ[R] N) (x : M) :
    (((A.symm.prodCongr (LinearEquiv.refl R N)).trans (equationRowShear B)) (A x,B x))=(x,0) := by
  change (A.symm (A x),B x-B (A.symm (A x)))=(x,0)
  simp

#print axioms equation_row_change_reduces_normal_plus_redundant_coordinates
end PPTRank
