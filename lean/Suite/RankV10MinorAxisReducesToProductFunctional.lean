import Suite.RankV10BinaryPencilCofactors
import Mathlib.RingTheory.Ideal.Prime

namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000

/-- The cofactor kernel equation reduced modulo a prime line factor:
if all other cofactors vanish but the distinguished one does not,
the distinguished pencil row vanishes on the whole line. -/
theorem cofactor_kernel_forces_distinguished_row_into_prime
    {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin n) R) (P : Ideal R) [P.IsPrime]
    (e : Fin (n+1)) (h₀ : signedTallMaximalMinors A e ∉ P)
    (hOthers : ∀ i, i ≠ e → signedTallMaximalMinors A i ∈ P) :
    ∀ j, A e j ∈ P := by
  classical
  intro j
  let f (i : Fin (n+1)) := A i j * signedTallMaximalMinors A i
  have hz := congrFun (signed_tall_maximal_minors_kernel A) j
  change (∑ i, f i) = 0 at hz
  have hsum : (∑ i ∈ Finset.univ.erase e, f i) ∈ P := by
    apply Ideal.sum_mem
    intro i hi
    exact P.mul_mem_left _ (hOthers i (Finset.ne_of_mem_erase hi))
  have he : f e ∈ P := by
    have H := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin (n+1)))) f (Finset.mem_univ e)
    rw [hz] at H
    rw [eq_neg_of_add_eq_zero_left H] at hsum
    simpa using P.neg_mem hsum
  exact ((inferInstance : P.IsPrime).mem_or_mem he).resolve_right h₀

/-- A nonzero linear row vanishing on a whole first hyperplane is
a literal product functional; this is the first-factor rank-one
factorization used after line division. -/
theorem vanishing_on_functional_kernel_gives_product_row
    {A V : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V]
    (T : A →ₗ[ℂ] V) (ℓ : A →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0)
    (hT : LinearMap.ker ℓ ≤ LinearMap.ker T) :
    ∃ v, ∀ x, T x = ℓ x • v := by
  classical
  obtain ⟨x,hx⟩ : ∃ x, ℓ x ≠ 0 := by
    by_contra! h
    exact hℓ (LinearMap.ext h)
  let a := (ℓ x)⁻¹ • x
  have ha : ℓ a=1 := by simp [a,hx]
  refine ⟨T a,fun y => ?_⟩
  have hy : y-ℓ y • a ∈ LinearMap.ker ℓ := by
    change ℓ (y-ℓ y • a)=0
    rw [map_sub,map_smul,smul_eq_mul,ha,mul_one,sub_self]
  have he := LinearMap.mem_ker.mp (hT hy)
  rwa [map_sub,map_smul,sub_eq_zero] at he

#print axioms cofactor_kernel_forces_distinguished_row_into_prime
#print axioms vanishing_on_functional_kernel_gives_product_row
end PPTRank
