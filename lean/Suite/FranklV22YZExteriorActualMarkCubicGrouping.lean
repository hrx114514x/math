import Suite.FranklV22YZExteriorActualOmittedPool
import Suite.FranklV22YZExteriorOriginalMarkStock

namespace FranklV22YZExteriorActualOneActive
open Finset FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZLateS30LiteralPrefix
open scoped BigOperators
variable {A I : Type*} [Fintype A] [Fintype I]

theorem cubic_grouped_selected_receipts (w x : I→ℝ) (hw : ∀ j,0≤w j)
    (hx : ∀ j,0≤x j) (M : 0<∑ j,w j) :
    (∑ j,w j*x j)^3/(∑ j,w j)^2 ≤ ∑ j,w j*(x j)^3 := by
  let mass := ∑ j,w j
  let first := ∑ j,w j*x j
  let t := first/mass
  have t0 : 0≤t := div_nonneg (sum_nonneg (fun i _=>mul_nonneg (hw i) (hx i))) M.le
  have A (j : I) : 3*t^2*x j-2*t^3≤(x j)^3 := by
    have E := mul_nonneg (sq_nonneg (x j-t)) (add_nonneg (hx j) (mul_nonneg (by norm_num : (0:ℝ)≤2) t0))
    nlinarith only [E]
  have S := sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_left (A j) (hw j))
  have E (j : I) : w j*(3*t^2*x j-2*t^3)=3*t^2*(w j*x j)-2*t^3*w j := by ring
  simp_rw [E] at S
  rw [sum_sub_distrib,←mul_sum,←mul_sum] at S
  change 3*t^2*first-2*t^3*mass≤_ at S
  change first^3/mass^2≤_
  have D : t*mass=first := div_mul_cancel₀ _ M.ne'
  rw [←D]
  calc
    (t*mass)^3/mass^2 = t^3*mass := by field_simp [M.ne']; ring
    _ = 3*t^2*first-2*t^3*mass := by rw [←D]; ring
    _ ≤ _ := S

/-- Actual quadratic/cubic omitted pool events pay a cubic moment on every
chosen set of present-bit receipts. This gives the cubic denominator
(M^2) for the selected mass, before the source's mark and leak bounds. -/
theorem actual_mark_omitted_pool_cubic_grouping {m n : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (defaultPair : A×A)
    (H : A→Fin m→Bool) (X : A→Fin n→Bool) (i : Fin n)
    (r : I→(Fin m→ℕ) × (Fin n→Bool)) (ri : ∀ j,(r j).2 i=true)
    (r0 : ∀ j,0<commonMass (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) (r j))
    (w : I→ℝ) (w0 : ∀ j,0≤w j) (M : 0<∑ j,w j) :
    let q := fun j=>commonLaw (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) defaultPair (r j)
    let split := fun j=>oneReturnEvent (q j) (fun z=>X z.1 i≠X z.2 i)
    (∑ j,w j*(split j/2))^3/(∑ j,w j)^2 ≤
      ∑ j,w j*returnRectangle (k:=3) (q j) (fun _ z=>X z.1 i=false) := by
  dsimp only
  simp_rw [fun j=>actual_exterior_omitted_pool_of_present_receipt 3 p p0 defaultPair H X i (r j) (ri j) (r0 j)]
  apply cubic_grouped_selected_receipts _ _ w0 _ M
  intro j
  rw [←actual_exterior_omission_is_half_split p p0 defaultPair H X i (r j) (ri j) (r0 j)]
  classical
  unfold oneReturnEvent
  apply sum_nonneg
  intro z _
  have Q : 0≤commonLaw (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) defaultPair (r j) z := by
    unfold commonLaw commonJoint
    rw [if_neg (r0 j).ne']
    apply div_nonneg _ (r0 j).le
    split
    · exact mul_nonneg (p0 _) (p0 _)
    · exact le_rfl
  split <;> simp [Q]

end FranklV22YZExteriorActualOneActive
#print axioms FranklV22YZExteriorActualOneActive.actual_mark_omitted_pool_cubic_grouping

