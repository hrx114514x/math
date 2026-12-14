import Suite.PPTV22PaddedCertificate
import Suite.PPTV15SeparablePrecompose

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def hsPair (X Y : Matrix A A ℂ) : ℂ := ∑ a,∑ b, star (X a b)*Y a b

def hsAdjointChoi (X : Matrix (A×B) (A×B) ℂ) : Matrix (B×A) (B×A) ℂ :=
  (swapParties X).map star

theorem mapFromChoi_hsAdjoint (C : Matrix (A×B) (A×B) ℂ) (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    hsPair (mapFromChoi C X) Y = hsPair X (mapFromChoi (hsAdjointChoi C) Y) := by
  simp only [hsPair,mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    hsAdjointChoi,swapParties,Matrix.submatrix_apply,Matrix.map_apply,
    star_sum,star_mul',Finset.mul_sum,Finset.sum_mul,Prod.fst_swap,Prod.snd_swap]
  let z (i j : A) (k l : B) := star (X i j)*star (C (i,k) (j,l))*Y k l
  change (∑ k,∑ l,∑ i,∑ j,z i j k l) =
    ∑ i,∑ j,∑ k,∑ l,star (X i j)*(Y k l*star (C (i,k) (j,l)))
  calc
    _ = ∑ k,∑ i,∑ j,∑ l,z i j k l := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i,∑ j,∑ k,∑ l,z i j k l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = _ := by
      simp only [z]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring

theorem rational_real_scalar {z : ℂ} (h : CoeffRat z) : star z=z := by
  obtain ⟨q,rfl⟩ := h
  simp

theorem hsAdjointChoi_real_swap (C : Matrix (A×B) (A×B) ℂ) (h : EntryRat C) :
    hsAdjointChoi C=swapParties C := by
  ext p q
  exact rational_real_scalar (h _ _)

theorem hsAdjointChoi_involutive (C : Matrix (A×B) (A×B) ℂ) :
    hsAdjointChoi (hsAdjointChoi C)=C := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  simp [hsAdjointChoi,swapParties]

theorem hsAdjointChoi_link (C : Matrix (A×B) (A×B) ℂ) (h : RationalPPTLink C) :
    RationalPPTLink (hsAdjointChoi C) := by
  rw [hsAdjointChoi_real_swap C h.2.2.2]
  refine ⟨swapParties_psd C h.1,?_,?_,fun i j => h.2.2.2 _ _⟩
  · ext i j
    exact congrFun (congrFun h.2.2.1 i.swap) j.swap
  · ext i j
    exact congrFun (congrFun h.2.1 i.swap) j.swap

theorem hsAdjointChoi_trace (C : Matrix (A×B) (A×B) ℂ) (h : EntryRat C) :
    (hsAdjointChoi C).trace=C.trace := by
  rw [hsAdjointChoi_real_swap C h]
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,swapParties,Matrix.submatrix_apply,
    Prod.swap_prod_mk]
  exact Finset.sum_comm

theorem real_hsAdjoint_outgoing (C : Matrix (A×B) (A×B) ℂ) (h : EntryRat C) :
    LeanSuite.GlueV10.marginalR (hsAdjointChoi C)=LeanSuite.GlueV10.marginalL C := by
  rw [hsAdjointChoi_real_swap C h]
  rfl

theorem real_hsAdjoint_incoming (C : Matrix (A×B) (A×B) ℂ) (h : EntryRat C) :
    LeanSuite.GlueV10.marginalL (hsAdjointChoi C)=LeanSuite.GlueV10.marginalR C := by
  rw [hsAdjointChoi_real_swap C h]
  rfl

#print axioms mapFromChoi_hsAdjoint
#print axioms hsAdjointChoi_link
end
end LeanSuite.PPTSlot
