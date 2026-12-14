import Suite.PPTV23RationalizeChain
import Suite.PPTV22IndexedCertificate

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "J" => PPTChoi.choi

theorem quant_real_relabel_link {D E : Type} [Fintype D] [Fintype E]
    [DecidableEq D] [DecidableEq E] (a : D≃A) (b : E≃B)
    (X : Matrix (A×B) (A×B) ℂ) (h : RealPPTLink X) :
    RealPPTLink (relabelChoi a b X) := by
  refine ⟨h.1.submatrix _,?_,?_,fun i j => h.2.2.2 _ _⟩
  · ext i j
    exact congrFun (congrFun h.2.1 (a.prodCongr b i)) (a.prodCongr b j)
  · ext i j
    exact congrFun (congrFun h.2.2.1 (a.prodCongr b i)) (a.prodCongr b j)

theorem quant_real_PPT_link_zeros (A B : Type) [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] : RealPPTLink (0:Matrix (A×B) (A×B) ℂ) :=
  ⟨Matrix.PosSemidef.zero,rfl,rfl,fun _ _=>by simp⟩

structure QuantRealIndexedForward (cap n : ℕ) (X : Matrix (A×B) (A×B) ℂ) where
  H : Fin (n+1)→Type
  [instF : ∀ i,Fintype (H i)]
  [instD : ∀ i,DecidableEq (H i)]
  inhabited_blocks : ∀ i,0<Fintype.card (H i)
  size : ∀ i,Fintype.card (H i)≤cap
  a : H 0≃A
  b : H (Fin.last n)≃B
  F : DependentBlockMaps H
  support : ∀ i j : Fin (n+1),j.val≠i.val+1→F i j=0
  nonzero : ∀ i j : Fin (n+1),j.val=i.val+1→J (F i j)≠0
  cert : ∀ i j,RealPPTLink (J (F i j))
  power : J (dependentBlockPow H F (n-1) 0 (Fin.last n))=relabelChoi a b X

attribute [instance] QuantRealIndexedForward.instF QuantRealIndexedForward.instD

theorem quant_real_prepend_nonzero_support {n : ℕ} (H : Fin (n+1)→Type)
    [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
    (F : DependentBlockMaps H)
    (X : Matrix (A×H 0) (A×H 0) ℂ) (hx : RealPPTLink X) (xnz : X≠0)
    (fs : ∀ i j : Fin (n+1), j.val≠i.val+1 → F i j=0)
    (fn : ∀ i j : Fin (n+1), j.val=i.val+1 → J (F i j)≠0)
    (fc : ∀ i j : Fin (n+1), RealPPTLink (J (F i j))) :
    let T := prependTypes A H
    letI _ := prependFintype A H
    letI _ := prependDecidableEq A H
    let P := prependForwardMaps H F (mapFromChoi X)
    (∀ i j : Fin (n+2), j.val≠i.val+1 → P i j=0) ∧
    (∀ i j : Fin (n+2), j.val=i.val+1 → J (P i j)≠0) ∧
    (∀ i j : Fin (n+2), RealPPTLink (J (P i j))) := by
  dsimp only
  letI : ∀ i,Fintype (prependTypes A H i) := prependFintype A H
  letI : ∀ i,DecidableEq (prependTypes A H i) := prependDecidableEq A H
  refine ⟨?_,?_,?_⟩
  · intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact prependForwardMaps_zero_zero H F _
      | succ j =>
        have ne : j≠0 := by intro e; subst j; exact h rfl
        exact prependForwardMaps_zero_succ_ne H F _ j ne
    | succ i =>
      cases j using Fin.cases with
      | zero => exact prependForwardMaps_succ_zero H F _ i
      | succ j => rw [prependForwardMaps_succ_succ]; exact fs i j (by simp at h ⊢; omega)
  · intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        have eq : j=0 := by apply Fin.ext; simp at h ⊢; omega
        subst j
        rw [prependForwardMaps_zero_one,choi_mapFromChoi]
        exact xnz
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j => rw [prependForwardMaps_succ_succ]; exact fn i j (by simp at h ⊢; omega)
  · intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rw [prependForwardMaps_zero_zero,choi_linear_zero]; exact quant_real_PPT_link_zeros _ _
      | succ j =>
        by_cases h : j=0
        · subst j; rw [prependForwardMaps_zero_one,choi_mapFromChoi]; exact hx
        · rw [prependForwardMaps_zero_succ_ne H F _ j h,choi_linear_zero]; exact quant_real_PPT_link_zeros _ _
    | succ i =>
      cases j using Fin.cases with
      | zero => rw [prependForwardMaps_succ_zero,choi_linear_zero]; exact quant_real_PPT_link_zeros _ _
      | succ j => rw [prependForwardMaps_succ_succ]; exact fc i j


#print axioms quant_real_prepend_nonzero_support
end
end LeanSuite.PPTSlot
