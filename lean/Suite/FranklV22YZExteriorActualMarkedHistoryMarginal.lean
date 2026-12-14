import Suite.FranklV22YZExteriorActualJointLawFusion
import Suite.FranklV22YZExteriorActualDiscountedThreeReturn

namespace FranklV22YZExteriorActualMarkedHistoryMarginal
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualCoarseOverflow FranklV22YZExteriorActualJointLawFusion
open scoped BigOperators
open Classical
variable {S R J : Type*} [Fintype S] [Fintype R] [Fintype J]

theorem three_identical_history_weights (w g : J→ℝ) (i : Fin 3) :
    (∑ h : Fin 3→J,(∏ j,w (h j))*g (h i)) =
       (∑ b,w b*g b)*(∑ b,w b)^2 := by
  classical
  let v : Fin 3→J→ℝ := fun j b=>if j=i then g b else 1
  have L (h : Fin 3→J) : (∏ j,v j (h j))=g (h i) := by
    simp [v,Finset.prod_ite_eq]
  simp_rw [←L,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun j b=>w b*v j b)]
  fin_cases i <;> simp [v,Fin.prod_univ_succ] <;> ring

theorem product_mark_indicator (h : Fin 3→J) (w : J→ℝ) (mark : J→Prop) :
    (∏ i,if mark (h i) then w (h i) else 0)=if ∀ i,mark (h i) then ∏ i,w (h i) else 0 := by
  classical
  by_cases H : ∀ i,mark (h i)
  · simp [H]
  · rw [if_neg H]
    push_neg at H
    obtain ⟨i,I⟩ := H
    apply prod_eq_zero (mem_univ i)
    simp [I]

/-- Under the exact conditional product on all three own-history records,
the discount for a one-slot payoff is the square of the genuine single-return
mark probability; the payoff's own mark is also included. -/
theorem actual_history_marked_margin (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : S→R) (hist : S→J) (d : S) (present : R→Bool) (mark : J→Prop)
    (g : R×J→ℝ) (i : Fin 3) :
    let q := commonLaw p receipt d
    let qMark := fun r=>∑ j,if mark j then commonMass (q r) hist j else 0
    let f := fun a=>(receipt a,hist a)
    (∑ r, (if present r then commonMass p receipt r else 0) *
      (∑ h : Fin 3→J,if ∀ j,mark (h j) then historyWeight (q r) hist h*g (r,h i) else 0)) =
      ∑ z,commonMass p f z * (if present z.1 ∧ mark z.2 then (qMark z.1)^2 else 0)*g z := by
  classical
  dsimp only
  let q := commonLaw p receipt d
  let mw := fun r j=>if mark j then commonMass (q r) hist j else 0
  let m := fun r=>∑ j,mw r j
  let gR := fun r h=>g (r,h)
  change (∑ r,(if present r then commonMass p receipt r else 0) *
      (∑ h : Fin 3→J,if ∀ j,mark (h j) then historyWeight (q r) hist h*gR r (h i) else 0)) =
      ∑ z,commonMass p (fun a=>(receipt a,hist a)) z *
        (if present z.1 ∧ mark z.2 then (m z.1)^2 else 0)*g z
  have H (r : R) :
      (∑ h : Fin 3→J,if ∀ j,mark (h j) then historyWeight (q r) hist h*gR r (h i) else 0)=
        (∑ b,mw r b*gR r b)*(m r)^2 := by
    rw [←three_identical_history_weights (mw r) (gR r) i]
    apply sum_congr rfl
    intro h _
    unfold mw historyWeight
    rw [product_mark_indicator]
    by_cases J : ∀ j,mark (h j) <;> simp [J]
  simp_rw [H]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  simp_rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [joint_history_mass_factor p p0 p1 receipt hist d]
  cases T : present r <;> by_cases U : mark b <;> simp [T,U,mw,q,gR] <;> ring

end FranklV22YZExteriorActualMarkedHistoryMarginal
#print axioms FranklV22YZExteriorActualMarkedHistoryMarginal.actual_history_marked_margin
