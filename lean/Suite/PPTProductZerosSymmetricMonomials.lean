import Suite.PPTProductZerosSymmetricOrbitSpan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace LeanSuite.PPTSlot
open Finset Matrix Real
open scoped Matrix BigOperators

def pencilInputPureTensor {j : ℕ} (x : Fin 3→ℂ) (u : Fin j→Fin 3) : ℂ :=
  ∏ i,x (u i)

theorem pencil_input_tensor_hist_monomial {j : ℕ} (x : Fin 3→ℂ) (u : Fin j→Fin 3) :
    pencilInputPureTensor x u = ∏ a:Fin 3,x a^(pencilInputPowersCounts u a) := by
  classical
  unfold pencilInputPureTensor
  calc
    _ = ∏ a:Fin 3, ∏ i∈univ.filter (fun i=>u i=a),x (u i) :=
      (Finset.prod_fiberwise univ u (fun i=>x (u i))).symm
    _ = _ := by
      apply prod_congr rfl
      intro a _
      calc
        _ = ∏ _i∈univ.filter (fun i=>u i=a), x a := by
          apply prod_congr rfl
          intro i H
          rw [(mem_filter.mp H).2]
        _ = _ := by rw [prod_const]; rfl

/-- The original projected tensor coordinate is an actual monomial,
scaled by the nonzero square root of its histogram multiplicity. -/
theorem pencil_actual_input_projected_monomial {j : ℕ} (x : Fin 3→ℂ)
    (a : PencilInputPowerHist j) :
    ((pencilInputSymInclusionC j)ᴴ *ᵥ pencilInputPureTensor x) a =
      (↑(√((pencilInputPowerFiber a).card:ℝ)):ℂ)*
        (∏ c:Fin 3,x c^(a.val c)) := by
  classical
  let F := pencilInputPowerFiber a
  let z : ℝ := √((F.card:ℝ))
  let p : ℂ := ∏ c:Fin 3,x c^(a.val c)
  have Z : 0<z := sqrt_pos.2 (Nat.cast_pos.mpr (pencilInputPowerFiber_pos a))
  have ZNZ : (z:ℂ)≠0 := by exact_mod_cast Z.ne'
  have E : z*z=(F.card:ℝ) := by
    rw [←pow_two]; exact sq_sqrt (Nat.cast_nonneg _)
  have EC : (z:ℂ)*(z:ℂ)=(F.card:ℂ) := by exact_mod_cast E
  calc
    _ = ∑ u, if u∈F then (z:ℂ)⁻¹*p else 0 := by
      rw [Matrix.mulVec,dotProduct]
      apply sum_congr rfl
      intro u _
      by_cases M : u∈F
      · have H : pencilInputPowersCounts u=a.val := (mem_filter.mp M).2
        simp only [Matrix.conjTranspose_apply,pencilInputSymInclusionC,pencilInputSymInclusion,
          show pencilInputPowerFiber a=F from rfl,if_pos M,Complex.star_def,Complex.conj_ofReal,
          pencil_input_tensor_hist_monomial,H,z,p]
        rw [Complex.ofReal_inv]
      · simp only [Matrix.conjTranspose_apply,pencilInputSymInclusionC,pencilInputSymInclusion,
          show pencilInputPowerFiber a=F from rfl,if_neg M,Complex.ofReal_zero,star_zero,zero_mul]
    _ = ∑ u∈F, (z:ℂ)⁻¹*p := by
      rw [←sum_filter]
      congr 1
      ext u
      simp
    _ = (z:ℂ)*p := by
      rw [sum_const,nsmul_eq_mul,←EC]
      field_simp
      ring

end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_input_tensor_hist_monomial
#print axioms LeanSuite.PPTSlot.pencil_actual_input_projected_monomial
