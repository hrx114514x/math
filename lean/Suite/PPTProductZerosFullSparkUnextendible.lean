import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Sym.Card

namespace LeanSuite.PPTSlot
open Finset Matrix
open scoped BigOperators
variable {I A B K : Type*} [Fintype I] [Fintype A] [Fintype B] [Field K]
variable [DecidableEq A] [DecidableEq B]

/-- Every square row selection of a full-spark list is nonsingular. A
nonzero coefficient vector therefore vanishes on strictly fewer labels
than the number of columns. -/
theorem pencil_full_spark_fewer_zero_labels (V : I→A→K)
    (M : ∀ e : A↪I, (Matrix.of fun a b=>V (e a) b).det≠0)
    (u : A→K) (U : u≠0) :
    letI := Classical.decEq K
    (univ.filter fun i=>∑ a,V i a*u a=0).card<Fintype.card A := by
  classical
  let Z : Finset I := univ.filter fun i=>∑ a,V i a*u a=0
  change Z.card<Fintype.card A
  by_contra! L
  obtain ⟨T,TZ,hT⟩ := exists_subset_card_eq L
  let q : A ≃ {i // i∈T} := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hT])
  let e : A↪I := q.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let G : Matrix A A K := Matrix.of fun a b=>V (e a) b
  have Gdet : G.det≠0 := M e
  have Ginv : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).2 (isUnit_iff_ne_zero.mpr Gdet)
  have gx : G *ᵥ u=0 := by
    funext a
    exact (mem_filter.mp (TZ (q a).property)).2
  exact U ((Matrix.mulVec_injective_iff_isUnit.mpr Ginv) (gx.trans (Matrix.mulVec_zero G).symm))

/-- The two distinct zero-label sets cannot cover the same source panel.
The coefficients need no conjugation restriction. -/
theorem pencil_two_full_spark_lists_unextendible
    (V : I→A→K) (W : I→B→K)
    (M : ∀ e : A↪I, (Matrix.of fun a b=>V (e a) b).det≠0)
    (N : ∀ e : B↪I, (Matrix.of fun a b=>W (e a) b).det≠0)
    (shape : Fintype.card A+Fintype.card B≤Fintype.card I+1)
    (u : A→K) (v : B→K) (U : u≠0) (V0 : v≠0) :
    ∃ i, (∑ a,V i a*u a)*(∑ b,W i b*v b)≠0 := by
  classical
  by_contra! H
  let F : Finset I := univ.filter fun i=>∑ a,V i a*u a=0
  let G : Finset I := univ.filter fun i=>∑ b,W i b*v b=0
  have HF : F.card<Fintype.card A := pencil_full_spark_fewer_zero_labels V M u U
  have HG : G.card<Fintype.card B := pencil_full_spark_fewer_zero_labels W N v V0
  have Both : F∪G=(univ : Finset I) := by
    ext i
    simp only [F,G,mem_union,mem_filter,mem_univ,true_and,iff_true]
    exact mul_eq_zero.mp (H i)
  have C := card_union_le F G
  rw [Both,card_univ] at C
  omega

private theorem twice_choose_two (n : ℕ) : 2*n.choose 2=n*(n-1) := by
  have D : 2∣n*(n-1) := by
    by_cases E : 2∣n
    · exact dvd_mul_of_dvd_left E _
    · have V : 2∣n-1 := by omega
      exact dvd_mul_of_dvd_right V _
  rw [Nat.choose_two_right,mul_comm 2,Nat.div_mul_cancel D]

theorem pencil_original_rectangle_card (r s : ℕ) (H : r+s+1≤r*s) :
    (r+2).choose 2+(s+2).choose 2≤(r+s+1).choose 2+1 := by
  have C : 2*(r+s+1).choose 2+2*(r+s+2) =
      2*(r+2).choose 2+2*(s+2).choose 2+2*(r*s) := by
    rw [twice_choose_two (r+s+1),twice_choose_two (r+2),twice_choose_two (s+2)]
    rw [show r+s+1-1=r+s by omega,show r+2-1=r+1 by omega,show s+2-1=s+1 by omega]
    ring
  omega

end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_full_spark_fewer_zero_labels
#print axioms LeanSuite.PPTSlot.pencil_two_full_spark_lists_unextendible
#print axioms LeanSuite.PPTSlot.pencil_original_rectangle_card
