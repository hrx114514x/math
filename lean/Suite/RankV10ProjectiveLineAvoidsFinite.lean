import Suite.RankV10PolynomialImageAvoidance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace PPTRank
local instance : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
open scoped BigOperators
set_option maxHeartbeats 1500000

/-- Every finite collection of nonzero vectors in a three-dimensional
complex space misses an actual two-dimensional hyperplane. -/
theorem projective_line_avoids_finite_points
    {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (hA : Module.finrank ℂ A = 3) (t : Finset A)
    (ht : ∀ x ∈ t, x ≠ 0) :
    ∃ L : A →ₗ[ℂ] ℂ, L ≠ 0 ∧
      Module.finrank ℂ (LinearMap.ker L) = 2 ∧
      ∀ x ∈ t, L x ≠ 0 := by
  classical
  let e := Module.finBasisOfFinrankEq ℂ A hA
  let U := insert (e 0) t
  have hU (x : A) (hx : x ∈ U) : x ≠ 0 := by
    rcases Finset.mem_insert.mp hx with h|h
    · rw [h]
      exact e.ne_zero 0
    · exact ht x h
  let p (x : A) : MvPolynomial (Fin 3) ℂ :=
    ∑ i, MvPolynomial.C (e.equivFun x i) * MvPolynomial.X i
  have hp (x : A) (hx : x ∈ U) : p x ≠ 0 := by
    intro h
    apply hU x hx
    apply e.equivFun.injective
    ext i
    have he := congrArg (MvPolynomial.eval (fun j => if i = j then 1 else 0)) h
    simp only [p,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,map_zero,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at he
    simpa using he
  let G := ∏ x ∈ U, p x
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  obtain ⟨q,hq⟩ : ∃ q, MvPolynomial.eval q G ≠ 0 := by
    by_contra! h
    exact hG (MvPolynomial.funext (fun q => by rw [h q,map_zero]))
  let L : A →ₗ[ℂ] ℂ := ∑ i : Fin 3, q i • e.coord i
  have hL (x : A) (hx : x ∈ U) : L x ≠ 0 := by
    intro h
    apply hq
    rw [show G = ∏ x ∈ U, p x from rfl,map_prod]
    apply Finset.prod_eq_zero hx
    simp only [p,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
    convert h using 1
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hne : L ≠ 0 := by
    intro h
    exact hL (e 0) (Finset.mem_insert_self _ _) (by rw [h]; rfl)
  refine ⟨L,hne,?_,fun x hx => hL x (Finset.mem_insert_of_mem hx)⟩
  have hR : LinearMap.range L = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    use (a / L (e 0)) • e 0
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ (hL (e 0) (Finset.mem_insert_self _ _))]
  have H := L.finrank_range_add_finrank_ker
  rw [hR,finrank_top,Module.finrank_self,hA] at H
  omega

#print axioms projective_line_avoids_finite_points
end PPTRank
