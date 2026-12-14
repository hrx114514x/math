import Suite.PPTV22ScaledForward
import Suite.PPTV15SeparableLocalCongruence

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B C D E F : Type}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

def relabelChoi (a : D≃A) (b : E≃B) (X : Matrix (A×B) (A×B) ℂ) :
    Matrix (D×E) (D×E) ℂ := X.submatrix (a.prodCongr b) (a.prodCongr b)

theorem relabelChoi_rationalPPTLink (a : D≃A) (b : E≃B)
    (X : Matrix (A×B) (A×B) ℂ) (h : RationalPPTLink X) :
    RationalPPTLink (relabelChoi a b X) := by
  refine ⟨h.1.submatrix _,?_,?_,fun i j => h.2.2.2 _ _⟩
  · ext i j
    exact congrFun (congrFun h.2.1 (a.prodCongr b i)) (a.prodCongr b j)
  · ext i j
    exact congrFun (congrFun h.2.2.1 (a.prodCongr b i)) (a.prodCongr b j)

theorem relabelChoi_zero_iff (a : D≃A) (b : E≃B) (X : Matrix (A×B) (A×B) ℂ) :
    relabelChoi a b X=0 ↔ X=0 := by
  constructor
  · intro h
    ext i j
    have z := congrFun (congrFun h ((a.prodCongr b).symm i)) ((a.prodCongr b).symm j)
    change X ((a.prodCongr b) ((a.prodCongr b).symm i))
      ((a.prodCongr b) ((a.prodCongr b).symm j))=0 at z
    simpa only [Equiv.apply_symm_apply] using z
  · rintro rfl
    rfl

theorem relabelChoi_entryContract (a : D≃A) (b : E≃B) (c : F≃C)
    (X : Matrix (A×B) (A×B) ℂ) (Y : Matrix (B×C) (B×C) ℂ) :
    entryContract (relabelChoi a b X) (relabelChoi b c Y)=relabelChoi a c (entryContract X Y) := by
  ext p q
  change (∑ e, ∑ e', X (a p.1,b e) (a q.1,b e') * Y (b e,c p.2) (b e',c q.2)) =
    ∑ u, ∑ u', X (a p.1,u) (a q.1,u') * Y (u,c p.2) (u',c q.2)
  have hh (e : E) := Equiv.sum_comp b (fun u' => X (a p.1,b e) (a q.1,u') * Y (b e,c p.2) (u',c q.2))
  simp_rw [hh]
  exact Equiv.sum_comp b (fun u => ∑ u', X (a p.1,u) (a q.1,u') * Y (u,c p.2) (u',c q.2))

theorem relabelChoi_productSeparable_iff (a : D≃A) (b : E≃B) (X : Matrix (A×B) (A×B) ℂ) :
    productSeparable (relabelChoi a b X) ↔ productSeparable X := by
  have move {P Q S T : Type} [Fintype P] [Fintype Q] [Fintype S] [Fintype T]
      [DecidableEq P] [DecidableEq Q] [DecidableEq S] [DecidableEq T]
      (f : S≃P) (g : T≃Q) (Z : Matrix (P×Q) (P×Q) ℂ) (h : productSeparable Z) :
      productSeparable (relabelChoi f g Z) := by
    obtain ⟨k,u,v,w,hw,rfl⟩ := h
    have h' := productSeparable_of_finite_sum (fun i s => u i (f s)) (fun i t => v i (g t)) w hw
    convert h' using 1
    ext i j
    simp only [relabelChoi,Matrix.submatrix_apply,Matrix.sum_apply]
    rfl
  constructor
  · intro h
    have hr := move a.symm b.symm _ h
    have e : relabelChoi a.symm b.symm (relabelChoi a b X)=X := by
      ext ⟨i,j⟩ ⟨i',j'⟩
      simp [relabelChoi]
    rwa [e] at hr
  · exact move a b X

#print axioms relabelChoi_entryContract
#print axioms relabelChoi_productSeparable_iff
end
end LeanSuite.PPTSlot
