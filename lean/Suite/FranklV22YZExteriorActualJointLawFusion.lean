import Suite.FranklV22YZExteriorActualHistoryOverflow

namespace FranklV22YZExteriorActualJointLawFusion
open Finset FranklV22YZLateS30LiteralPrefix
open scoped BigOperators
open Classical
variable {S R J : Type*} [Fintype S] [Fintype R] [Fintype J]

theorem joint_history_point_mass (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : S→R) (hist : S→J) (d : S) (r : R) (j : J) (a : S) :
    commonJoint p (fun a=>(receipt a,hist a)) (r,j) a =
      commonMass p receipt r *
        commonJoint (commonLaw p receipt d r) hist j a := by
  have F := (common_law_exact_factor p receipt d p0 p1).2.2.2.2.1
  classical
  by_cases J : hist a=j
  · have E : ((receipt a,hist a)=(r,j)) ↔ receipt a=r := by simp [J]
    unfold commonJoint
    rw [if_pos J,F]
    simp [commonJoint,E]
  · unfold commonJoint
    exact by simp [J]

theorem joint_history_mass_factor (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : S→R) (hist : S→J) (d : S) (r : R) (j : J) :
    commonMass p (fun a=>(receipt a,hist a)) (r,j) =
      commonMass p receipt r * commonMass (commonLaw p receipt d r) hist j := by
  unfold commonMass
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  exact joint_history_point_mass p p0 p1 receipt hist d r j a

/-- The physical posterior after holding the common receipt and actual own
history fixed is exactly the joint original-law posterior. Zero-mass fine
cells are not used by the integrated ledger. -/
theorem actual_receipt_own_history_fusion (p : S→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : S→R) (hist : S→J) (d : S) (r : R) (j : J)
    (P : 0<commonMass p (fun a=>(receipt a,hist a)) (r,j)) :
    commonLaw (commonLaw p receipt d r) hist d j =
      commonLaw p (fun a=>(receipt a,hist a)) d (r,j) := by
  classical
  let m := commonMass p receipt r
  let q := commonLaw p receipt d r
  let n := commonMass q hist j
  have H : commonMass p (fun a=>(receipt a,hist a)) (r,j)=m*n :=
    joint_history_mass_factor p p0 p1 receipt hist d r j
  have N : n≠0 := by
    intro Z
    rw [H,Z,mul_zero] at P
    exact (lt_irrefl 0) P
  have M : m≠0 := by
    intro Z
    rw [H,Z,zero_mul] at P
    exact (lt_irrefl 0) P
  funext a
  have E := joint_history_point_mass p p0 p1 receipt hist d r j a
  have L : commonLaw q hist d j a = commonJoint q hist j a/n := by
    unfold commonLaw
    rw [if_neg (show commonMass q hist j≠0 from N)]
  have U : commonLaw p (fun a=>(receipt a,hist a)) d (r,j) a =
      commonJoint p (fun a=>(receipt a,hist a)) (r,j) a/
        commonMass p (fun a=>(receipt a,hist a)) (r,j) := by
    unfold commonLaw
    rw [if_neg P.ne']
  change commonLaw q hist d j a=_
  rw [L,U,E,H]
  exact (mul_div_mul_left _ _ M).symm

end FranklV22YZExteriorActualJointLawFusion
#print axioms FranklV22YZExteriorActualJointLawFusion.actual_receipt_own_history_fusion
