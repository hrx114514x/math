import Suite.FranklV22YZExteriorS5ActualOrientationLift

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorS5ActualGroupedPoolCurvature
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

theorem originalReturnedLaw_normalized {n : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (d : A×A) :
    (∀ z : R×(Fin n→A×A),0≤originalReturnedLaw p receipt d z) ∧
      ∑ z : R×(Fin n→A×A),originalReturnedLaw p receipt d z=1 := by
  have F := common_law_exact_factor p receipt d p0 p1
  constructor
  · intro z
    exact mul_nonneg (F.1 z.1) (prod_nonneg fun i _=>F.2.2.1 z.1 (z.2 i))
  · unfold originalReturnedLaw
    rw [Fintype.sum_prod_type]
    simp_rw [←mul_sum,←Fintype.prod_sum,F.2.2.2.1,prod_const_one,mul_one]
    exact F.2.1

theorem positive_return_receipt_compatible {n : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (d : A×A) (z : R×(Fin n→A×A))
    (Z : 0<originalReturnedLaw p receipt d z) : ∀ j,receipt (z.2 j)=z.1 := by
  intro j
  by_contra B
  let q := commonLaw p receipt d
  have F := (common_law_exact_factor p receipt d p0 p1).2.2.2.2.1 z.1 (z.2 j)
  have E : commonMass p receipt z.1*q z.1 (z.2 j)=0 := by simpa [commonJoint,B,q] using F
  rcases mul_eq_zero.mp E with H | H
  · simp [originalReturnedLaw,H] at Z
  · have H0 : (∏ i,q z.1 (z.2 i))=0 := prod_eq_zero (mem_univ j) H
    exact (lt_irrefl (0:ℝ)) (by simpa [originalReturnedLaw,q,H0] using Z)

theorem actual_orientation_is_original_omitting_pool {n : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2))
    (h : Fin n→J) (σ : Fin n→Fin 2) :
    orientationMass p receipt hist d gate om h σ =
      oneReturnEvent (originalReturnedLaw p receipt d)
        (fun z=>gate z.1=true ∧ seenHistory hist z=h ∧ poolOmit om z.2 σ) := by
  rw [actual_orientation_is_original_joint_event p p0 p1 receipt hist d gate om h σ]
  classical
  unfold oneReturnEvent
  apply sum_congr rfl
  intro z _
  rcases eq_or_lt_of_le ((originalReturnedLaw_normalized (n:=n) p p0 p1 receipt d).1 z) with Z | Z
  · simp [←Z]
  · by_cases G : gate z.1=true
    · have Compatible := positive_return_receipt_compatible p p0 p1 receipt d z Z
      have E (i : Fin n) : ¬(om (z.2 i).1=true ∧ om (z.2 i).2=true) := by
        rintro ⟨L,R⟩
        have A := T (z.2 i)
        simp [Compatible i,G,L,R] at A
      have F := gated_pool_iff_sole om z.2 σ E
      by_cases H : seenHistory hist z=h
      · by_cases W : poolOmit om z.2 σ
        · rw [if_pos ⟨G,H,F.mp W⟩,if_pos ⟨G,H,W⟩]
        · have V : ¬ ∀ i,selectedSole om (σ i) (z.2 i) := fun U=>W (F.mpr U)
          simp only [G,H,true_and,if_neg W,if_neg V]
      · simp [H]
    · simp [G]

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_orientation_is_original_omitting_pool
