import Suite.PPTV15BlockCollapse
import Suite.PPTChoi

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {L D B Q T : Type} [Fintype D]
local notation "M" => Matrix (L×D) (L×D) ℂ
local notation "N" => Matrix (D×B) (D×B) ℂ

def entryContract (J : M) (R : N) : Matrix (L×B) (L×B) ℂ :=
  Matrix.of fun p p' => ∑ d, ∑ d', J (p.1,d) (p'.1,d') * R (d,p.2) (d',p'.2)

theorem entryContract_from_Choi [DecidableEq L] [DecidableEq D] [DecidableEq B]
    (G : Matrix L L ℂ→ₗ[ℂ]Matrix D D ℂ) (H : Matrix D D ℂ→ₗ[ℂ]Matrix B B ℂ) :
    PPTChoi.choi (H.comp G)=entryContract (PPTChoi.choi G) (PPTChoi.choi H) :=
  PPTChoi.choi_comp G H

def contractLocal (X : Matrix D D ℂ) (R : N) : Matrix B B ℂ :=
  Matrix.of fun i j => ∑ d, ∑ d', X d d' * R (d,i) (d',j)

theorem contractLocal_add (X Y : Matrix D D ℂ) (R : N) :
    contractLocal (X+Y) R=contractLocal X R+contractLocal Y R := by
  ext i j
  simp only [contractLocal,Matrix.of_apply,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

theorem contractLocal_smul (X : Matrix D D ℂ) (R : N) (c : ℂ) :
    contractLocal (c•X) R=c•contractLocal X R := by
  ext i j
  simp only [contractLocal,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

/-- Exact commutation of collapsing the test labels with pulling the
next Choi map into the left tensor factor. This directly transfers
the original block identities to the next compositional stage. -/
theorem collapse_entryContract [Fintype T] [DecidableEq Q] [DecidableEq T]
    (J : Matrix ((Q×T)×D) ((Q×T)×D) ℂ)
    (R : N) (q q' : Q) :
    collapseTest (entryContract J R) q q' = contractLocal (collapseTest J q q') R := by
  ext i j
  simp only [collapseTest,entryContract,contractLocal,Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  let f (a b : T) (d d' : D) := J ((q,a),d) ((q',b),d')*R (d,i) (d',j)
  change (∑ a, ∑ b, ∑ d, ∑ d', f a b d d') = ∑ d, ∑ d', ∑ a, ∑ b, f a b d d'
  calc
    _ = ∑ a, ∑ d, ∑ b, ∑ d', f a b d d' := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ d', f a b d d' := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ d', ∑ b, f a b d d' := by
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm

#print axioms entryContract_from_Choi
#print axioms collapse_entryContract
end
end LeanSuite.PPTSlot
