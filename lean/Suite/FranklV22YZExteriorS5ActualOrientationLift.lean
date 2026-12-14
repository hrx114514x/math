import Suite.FranklV22YZExteriorS5ActualOrientationMix
import Suite.FranklV22YZExteriorS5ActualGroupedPoolCurvature

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualUniqueOmittingPool
open FranklV22YZExteriorS5ActualGroupedPoolCurvature
open FranklV22YZExteriorS5ActualOrientationMoments
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

noncomputable def originalReturnedLaw {n : ℕ} (p : A×A→ℝ) (receipt : A×A→R)
    (d : A×A) (z : R×(Fin n→A×A)) :=
  commonMass p receipt z.1*∏ j,commonLaw p receipt d z.1 (z.2 j)

def seenHistory {n : ℕ} (hist : A×A→J) (z : R×(Fin n→A×A)) := fun i=>hist (z.2 i)

def selectedSole (om : A→Bool) (s : Fin 2) : A×A→Prop :=
  if s=0 then soleLeft om else soleRight om

theorem gated_pool_iff_sole {n : ℕ} (om : A→Bool) (z : Fin n→A×A)
    (σ : Fin n→Fin 2) (P : ∀ i,¬(om (z i).1=true ∧ om (z i).2=true)) :
    poolOmit om z σ ↔ ∀ i,selectedSole om (σ i) (z i) := by
  unfold poolOmit
  constructor
  · intro H i
    have A := H i
    have F := P i
    by_cases J : σ i=0
    · simp only [selectedSole,if_pos J,soleLeft]
      have T : om (z i).1=true := by unfold oriented at A; rw [if_pos J] at A; exact A
      refine ⟨T,?_⟩
      cases B : om (z i).2
      · rfl
      · exact (F ⟨T,B⟩).elim
    · simp only [selectedSole,if_neg J,soleRight]
      have T : om (z i).2=true := by unfold oriented at A; rw [if_neg J] at A; exact A
      refine ⟨?_,T⟩
      cases B : om (z i).1
      · rfl
      · exact (F ⟨B,T⟩).elim
  · intro H i
    have A := H i
    by_cases J : σ i=0
    · simp only [selectedSole,J,if_true,soleLeft] at A
      simp [oriented,J,A.1]
    · simp only [selectedSole,J,if_false,soleRight] at A
      simp [oriented,J,A.2]

private theorem common_weighted_event (q : A×A→ℝ)
    (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1)
    (hist : A×A→J) (d : A×A) (h : J) (E : A×A→Prop) :
    commonMass q hist h * oneReturnEvent (commonLaw q hist d h) E =
      oneReturnEvent q (fun z=>hist z=h ∧ E z) := by
  classical
  have F := (common_law_exact_factor q hist d q0 q1).2.2.2.2.1
  unfold oneReturnEvent
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases G : E z <;> simp [G,F,commonJoint]

/-- The unnormalized orientation probability used in S5 equals the actual
literal joint event: no arbitrary input orientation masses. -/
theorem actual_orientation_is_original_joint_event {n : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (h : Fin n→J) (σ : Fin n→Fin 2) :
    orientationMass p receipt hist d gate om h σ =
      oneReturnEvent (originalReturnedLaw p receipt d)
        (fun z=>gate z.1=true ∧ seenHistory hist z=h ∧
          ∀ i,selectedSole om (σ i) (z.2 i)) := by
  classical
  let q := commonLaw p receipt d
  have F := common_law_exact_factor p receipt d p0 p1
  have Eq (r : R) :
      (∏ i,commonMass (q r) hist (h i)) *
        (∏ i,sideMass (q r) hist d om (h i) (σ i)) =
      returnRectangle (q r) (fun i z=>hist z=h i ∧ selectedSole om (σ i) z) := by
    rw [←Finset.prod_mul_distrib,return_rectangle_factor]
    apply prod_congr rfl
    intro i _
    have C := common_weighted_event (q r) (F.2.2.1 r) (F.2.2.2.1 r)
      hist d (h i) (selectedSole om (σ i))
    unfold selectedSole at C ⊢
    change commonMass (q r) hist (h i) *
      oneReturnEvent (commonLaw (q r) hist d (h i)) (if σ i=0 then soleLeft om else soleRight om)=_
    exact C
  calc
    _ = ∑ r,(if gate r then commonMass p receipt r else 0)*
        returnRectangle (q r) (fun i z=>hist z=h i ∧ selectedSole om (σ i) z) := by
      unfold orientationMass gateHistoryWeight
      apply sum_congr rfl
      intro r _
      change ((if gate r then commonMass p receipt r else 0) * (∏ i,commonMass (q r) hist (h i))) *
        (∏ i,sideMass (q r) hist d om (h i) (σ i)) = _
      rw [mul_assoc,Eq]
    _ = _ := ?_
  unfold oneReturnEvent originalReturnedLaw
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  by_cases G : gate r=true
  · simp only [G,if_true,true_and]
    unfold returnRectangle
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    have P :
        (∀ i,hist (v i)=h i ∧ selectedSole om (σ i) (v i)) ↔
        seenHistory hist (r,v)=h ∧ ∀ i,selectedSole om (σ i) (v i) := by
      constructor
      · intro H
        exact ⟨funext (fun i=>(H i).1),fun i=>(H i).2⟩
      · rintro ⟨H,T⟩ i
        exact ⟨congrFun H i,T i⟩
    by_cases E : ∀ i,hist (v i)=h i ∧ selectedSole om (σ i) (v i)
    · simp [E,P.mp E,q]
    · have G0 : ¬(seenHistory hist (r,v)=h ∧ ∀ i,selectedSole om (σ i) (v i)) := fun N=>E (P.mpr N)
      simp only [if_neg E, if_neg G0,mul_zero]
  · simp [G]

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_orientation_is_original_joint_event
