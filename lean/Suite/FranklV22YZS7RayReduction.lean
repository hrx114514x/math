import Suite.FranklV22YZS7Projection
import Suite.FranklV22YZS7Net
import Suite.FranklV22YZActualExteriorDebit
namespace FranklV22YZS7RayReduction
open Real Set Finset FranklV22YZS7Projection FranklV22YZS7Net
open FranklV22YZExteriorGram FranklV22YZActualExteriorDebit
open scoped BigOperators
theorem original_debit_from_ray_supports {I : Type*} [Fintype I] (w x : I→ℝ)
    (hw : ∀ i,0≤w i) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (t P : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hT : 0<D t t) (hP : 0≤P)
    (hDD : ∀ i,0≤D (x i) t)
    (hRay : ∀ j : ℕ, j≤80 →
      ∑ i,w i*(d₁ ((j:ℝ)/80)*anchorProjection (x i) t+d₂ ((j:ℝ)/80)*orthogonalResidual (x i) t)
      ≤ sqrt (0.21576*(1-1/(80^2:ℝ)))*sqrt P) :
    debit w x≤0.21576*P := by
  let A := ∑ i,w i*anchorProjection (x i) t
  let B := ∑ i,w i*orthogonalResidual (x i) t
  have hA : 0≤A := sum_nonneg (fun i _ => mul_nonneg (hw i) (div_nonneg (hDD i) (sqrt_nonneg _)))
  have hB : 0≤B := sum_nonneg (fun i _ => mul_nonneg (hw i) (sqrt_nonneg _))
  obtain ⟨j,hj,H⟩ := original_rational_rays_cover A B hA hB
  have e1 : 0≤d₁ ((j:ℝ)/80) := by
    have j0 : 0≤(j:ℝ)/80 := by positivity
    have j1 : (j:ℝ)/80≤1 := (div_le_one (by norm_num)).2 (by exact_mod_cast hj)
    unfold d₁
    exact div_nonneg (by nlinarith only [mul_nonneg j0 (sub_nonneg.2 j1),j1]) (by positivity)
  have e2 : 0≤d₂ ((j:ℝ)/80) := by unfold d₂; positivity
  have S := hRay j hj
  simp_rw [mul_add,mul_left_comm (w _),sum_add_distrib,←mul_sum] at S
  change d₁ ((j:ℝ)/80)*A+d₂ ((j:ℝ)/80)*B≤_ at S
  have Q := H.trans (pow_le_pow_left₀ (add_nonneg (mul_nonneg e1 hA) (mul_nonneg e2 hB)) S 2)
  rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤0.21576*(1-1/(80^2:ℝ))),sq_sqrt hP] at Q
  have V : ∑ i,∑ j,w i*w j*D (x i) (x j) ≤ A^2+B^2 := by
    have L := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) =>
      sum_le_sum (fun j (_ : j ∈ (univ : Finset I)) =>
        mul_le_mul_of_nonneg_left (actual_anchor_decomposition (x i) (x j) t (hx i) (hx j) ht hT)
          (mul_nonneg (hw i) (hw j))))
    simp_rw [mul_add,sum_add_distrib] at L
    have E (f : I→ℝ) :
        (∑ i,∑ j,w i*w j*(f i*f j))=(∑ i,w i*f i)^2 := by
      calc
        _ = ∑ i,(w i*f i)*(∑ j,w j*f j) := by
          apply sum_congr rfl
          intro i _
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [←sum_mul,pow_two]
    simpa [A,B,E] using L
  have W : A^2+B^2≤0.21576*P := by
    apply le_of_mul_le_mul_left _ (by norm_num : 0<1-1/(80^2:ℝ))
    convert Q using 1 <;> ring
  rw [actual_debit_kernel]
  exact V.trans W
#print axioms original_debit_from_ray_supports
end FranklV22YZS7RayReduction
