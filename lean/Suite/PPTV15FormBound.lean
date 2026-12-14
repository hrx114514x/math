import Suite.GlueV12MarginalQ
import Suite.PPTCompletion

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "form" => LeanSuite.GlueV10.form

def quadSize (u : D → ℂ) : ℝ := ∑ i, Complex.normSq (u i)
def quadRoot (u : D → ℂ) : ℝ := Real.sqrt (quadSize u)
def entryMass (X : Matrix D D ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖

theorem quadSize_nonneg (u : D → ℂ) : 0 ≤ quadSize u :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (u i))
theorem quadRoot_nonneg (u : D → ℂ) : 0 ≤ quadRoot u := Real.sqrt_nonneg _
theorem quadRoot_sq (u : D → ℂ) : quadRoot u ^ 2 = quadSize u :=
  Real.sq_sqrt (quadSize_nonneg u)
theorem entryMass_nonneg (X : Matrix D D ℂ) : 0 ≤ entryMass X :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _

theorem coord_norm_le_quadRoot (u : D → ℂ) (i : D) : ‖u i‖ ≤ quadRoot u := by
  apply (Real.le_sqrt (norm_nonneg _) (quadSize_nonneg u)).mpr
  rw [Complex.sq_norm]
  exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (u j)) (Finset.mem_univ i)

theorem form_one_real (u : D → ℂ) : form (1 : Matrix D D ℂ) u u = (quadSize u : ℂ) := by
  simp only [LeanSuite.GlueV10.form,Matrix.one_mulVec,dotProduct,Pi.star_apply,quadSize,Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self,Complex.star_def]

theorem form_add_vectors (X : Matrix D D ℂ) (u v : D → ℂ) :
    form X (u+v) (u+v) = form X u u+form X v v+form X u v+form X v u := by
  simp only [LeanSuite.GlueV10.form,star_add,Matrix.mulVec_add,dotProduct_add,add_dotProduct]
  ring

/-- Actual matrix entry estimate, uniform across all finite-dimensional
complex vectors. It supplies the finite norm constant in the source's
Schur argument, rather than taking a quadratic bound as an assumption. -/
theorem form_norm_bound (X : Matrix D D ℂ) (u v : D → ℂ) :
    ‖form X u v‖ ≤ entryMass X * (quadRoot u * quadRoot v) := by
  classical
  change ‖∑ i, star (u i) * (∑ j, X i j * v j)‖ ≤ _
  simp_rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, ‖∑ j, star (u i) * (X i j * v j)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖star (u i) * (X i j * v j)‖ := by
      exact Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖X i j‖ * (quadRoot u * quadRoot v) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul,norm_star]
      calc
        _ ≤ quadRoot u * (‖X i j‖ * quadRoot v) := by
          exact mul_le_mul (coord_norm_le_quadRoot u i)
            (mul_le_mul_of_nonneg_left (coord_norm_le_quadRoot v j) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (quadRoot_nonneg _)
        _ = _ := by ring
    _ = _ := by simp_rw [← Finset.sum_mul,entryMass]

theorem form_re_lower (X : Matrix D D ℂ) (u v : D → ℂ) :
    -(entryMass X * (quadRoot u * quadRoot v)) ≤ (form X u v).re := by
  have h := (Complex.abs_re_le_norm (form X u v)).trans (form_norm_bound X u v)
  exact (abs_le.mp h).1

#print axioms form_norm_bound
end
end LeanSuite.PPTSlot
