import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic

namespace PPTRank
open Complex

section
variable {H R : Type*} [AddCommGroup H] [Module ℂ H]
variable [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

/-- Crossed star-commutator for a linear family of normal blocks. -/
def bracket (F : H →ₗ[ℂ] R) (x y : H) :=
  star (F x) * F y - F y * star (F x)

private theorem bracket_add_left (F : H →ₗ[ℂ] R) (x y z : H) :
    bracket F (x+y) z = bracket F x z + bracket F y z := by
  simp only [bracket,map_add,star_add,add_mul,mul_add]
  abel

private theorem bracket_add_right (F : H →ₗ[ℂ] R) (x y z : H) :
    bracket F x (y+z) = bracket F x y + bracket F x z := by
  simp only [bracket,map_add,add_mul,mul_add]
  abel

private theorem bracket_smul_left (F : H →ₗ[ℂ] R) (c : ℂ) (x y : H) :
    bracket F (c • x) y = star c • bracket F x y := by
  simp only [bracket,map_smul,star_smul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub]

private theorem bracket_smul_right (F : H →ₗ[ℂ] R) (c : ℂ) (x y : H) :
    bracket F x (c • y) = c • bracket F x y := by
  simp only [bracket,map_smul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub]

/-- The normal-block polarization used in rank-bound.tex §3 and five-final.tex.
It proves the mixed commutator vanishes from normality of every member of
the complex-linear family. It does not invoke simultaneous diagonalization. -/
theorem commute_star_of_every_block_normal (F : H →ₗ[ℂ] R)
    (hn : ∀ x, star (F x) * F x = F x * star (F x)) (x y : H) :
    star (F x) * F y = F y * star (F x) := by
  have diag (z : H) : bracket F z z = 0 := sub_eq_zero.mpr (hn z)
  have sum0 := diag (x+y)
  simp only [bracket_add_left,bracket_add_right] at sum0
  simp only [diag,zero_add,add_zero] at sum0
  have diff0 := diag (x+Complex.I • y)
  simp only [bracket_add_left,bracket_add_right,bracket_smul_right,bracket_smul_left] at diff0
  simp only [diag,smul_zero,zero_add,add_zero,Complex.star_def,Complex.conj_I,neg_smul] at diff0
  have hdiff : bracket F x y - bracket F y x = 0 := by
    apply (smul_eq_zero.mp ?_).resolve_left Complex.I_ne_zero
    rw [smul_sub,sub_eq_add_neg]
    simpa only [add_comm] using diff0
  rw [← sub_eq_zero]
  change bracket F x y = 0
  rw [← sub_eq_zero.mp hdiff, ← two_smul ℂ] at sum0
  exact (smul_eq_zero.mp sum0).resolve_left (by norm_num)

end
#print axioms commute_star_of_every_block_normal
end PPTRank
