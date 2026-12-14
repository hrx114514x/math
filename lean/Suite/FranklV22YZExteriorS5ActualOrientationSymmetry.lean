import Suite.FranklV22YZExteriorS5ActualOrientationMix

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorS5ActualOrientationMoments
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

theorem actual_positive_receipt_swap
    (p : A→ℝ) (receipt : A×A→R) (d : A×A) (r : R)
    (Symm : ∀ z,receipt z.swap=receipt z)
    (P : 0<commonMass (fun z=>p z.1*p z.2) receipt r)
    (z : A×A) :
    commonLaw (fun z=>p z.1*p z.2) receipt d r z.swap =
      commonLaw (fun z=>p z.1*p z.2) receipt d r z := by
  unfold commonLaw
  rw [if_neg P.ne',if_neg P.ne',commonJoint,commonJoint,Symm z]
  by_cases E : receipt z=r
  · simp [E,Prod.swap,mul_comm]
  · simp [E]

theorem actual_positive_receipt_sole_means
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (om : A→Bool) (r : R)
    (Symm : ∀ z,receipt z.swap=receipt z)
    (P : 0<commonMass (fun z=>p z.1*p z.2) receipt r)
    (l : Fin 2) :
    let q := commonLaw (fun z=>p z.1*p z.2) receipt d r
    (∑ h,commonMass q hist h*sideMass q hist d om h l)=splitMean q hist d om/2 := by
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let q := commonLaw w receipt d r
  have Q := common_law_exact_factor w receipt d (fun z=>mul_nonneg (p0 _) (p0 _))
    (FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1)
  have S : oneReturnEvent q (soleLeft om)=oneReturnEvent q (soleRight om) := by
    unfold oneReturnEvent
    rw [←Equiv.sum_comp (Equiv.prodComm A A)]
    apply sum_congr rfl
    intro z _
    change (if soleLeft om z.swap then q z.swap else 0)=(if soleRight om z then q z else 0)
    change commonMass w receipt r > 0 at P
    have SQ : q z.swap=q z := actual_positive_receipt_swap p receipt d r Symm P z
    rw [SQ]
    have B : soleLeft om z.swap ↔ soleRight om z := by simp [soleLeft,soleRight,Prod.swap,and_comm]
    by_cases E : soleRight om z
    · simp only [if_pos E,if_pos (B.mpr E)]
    · simp only [if_neg E,if_neg (fun H=>E (B.mp H))]
  change (∑ h,commonMass q hist h*sideMass q hist d om h l)=splitMean q hist d om/2
  have H : splitMean q hist d om=oneReturnEvent q (soleLeft om)+oneReturnEvent q (soleRight om) := by
    rw [actual_splitMean_eq q (Q.2.2.1 r) (Q.2.2.2.1 r),split_eq_two_soles]
  have L (P : A×A→Prop) :=
    event_tower q (Q.2.2.1 r) (Q.2.2.2.1 r) hist d P
  fin_cases l
  · change (∑ h,commonMass q hist h*sideMass q hist d om h 0)=_
    simp only [sideMass,if_pos (show (0 : Fin 2)=0 by rfl),if_true]
    rw [L,H,S]
    ring
  · change (∑ h,commonMass q hist h*sideMass q hist d om h 1)=_
    have E : (1 : Fin 2)≠0 := by decide
    simp only [sideMass,if_neg E]
    rw [L,H,S]
    ring

/-- Actual equality of each one-return term in the orientation product.
When orientations differ the same actual geometric-mean g appears, not a
new fitted value. When they agree the two true means are each s/2. -/
theorem actual_original_orientation_axis
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (om : A→Bool) (r : R)
    (Symm : ∀ z,receipt z.swap=receipt z)
    (P : 0<commonMass (fun z=>p z.1*p z.2) receipt r)
    (l l' : Fin 2) :
    let q := commonLaw (fun z=>p z.1*p z.2) receipt d r
    (∑ h,commonMass q hist h*√(sideMass q hist d om h l*sideMass q hist d om h l'))=
      if l=l' then splitMean q hist d om/2 else gramMean q hist d om := by
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let q := commonLaw w receipt d r
  have Q := common_law_exact_factor w receipt d (fun z=>mul_nonneg (p0 _) (p0 _))
    (FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1)
  have M := common_law_exact_factor q hist d (Q.2.2.1 r) (Q.2.2.2.1 r)
  have S (h : J) (l : Fin 2) : 0≤sideMass q hist d om h l := event_nonneg _ (M.2.2.1 h) _
  change (∑ h,commonMass q hist h*√(sideMass q hist d om h l*sideMass q hist d om h l'))=_
  by_cases E : l=l'
  · subst l'
    rw [if_pos rfl]
    simp_rw [Real.sqrt_mul_self (S _ _)]
    exact actual_positive_receipt_sole_means p p0 p1 receipt hist d om r Symm P l
  · rw [if_neg E]
    fin_cases l <;> fin_cases l'
    · exact (E rfl).elim
    · change (∑ h,commonMass q hist h*√(sideMass q hist d om h 0*sideMass q hist d om h 1))=gramMean q hist d om
      have N : (1 : Fin 2)≠0 := by decide
      simp [sideMass,gramMean,N]
    · change (∑ h,commonMass q hist h*√(sideMass q hist d om h 1*sideMass q hist d om h 0))=gramMean q hist d om
      have N : (1 : Fin 2)≠0 := by decide
      simp [sideMass,gramMean,N,mul_comm]
    · exact (E rfl).elim

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_original_orientation_axis
