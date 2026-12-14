import Suite.PPTActivationComplexChain
import Suite.PPTV22IndexedCertificate
import Suite.PPTV15ActualIndexInduction
namespace LeanSuite.PPTSlot
open PPTActivationRepresented (PPTChoiPositive)
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "J" => PPTChoi.choi

structure ActivationIndexedLinkCertificate (n : ℕ) (X : Matrix (A×B) (A×B) ℂ) where
  H : Fin (n+1)→Type
  [instF : ∀ i,Fintype (H i)]
  [instD : ∀ i,DecidableEq (H i)]
  inhabited_blocks : ∀ i, 0<Fintype.card (H i)
  a : H 0 ≃ A
  b : H (Fin.last n) ≃ B
  F : DependentBlockMaps H
  support : ∀ i j : Fin (n+1), j.val≠i.val+1 → F i j=0
  nonzero : ∀ i j : Fin (n+1), j.val=i.val+1 → J (F i j)≠0
  cert : ∀ i j : Fin (n+1), PPTChoiPositive (J (F i j))
  power : J (dependentBlockPow H F (n-1) 0 (Fin.last n))=relabelChoi a b X

attribute [instance] ActivationIndexedLinkCertificate.instF ActivationIndexedLinkCertificate.instD

theorem activationPPTLink_zeros (A B : Type) [Fintype A] [Fintype B] :
    PPTChoiPositive (0:Matrix (A×B) (A×B) ℂ) :=
  ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.zero⟩

theorem activation_relabelChoi_PPTLink {C D E F : Type}
    [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
    (a : E≃C) (b : F≃D) (X : Matrix (C×D) (C×D) ℂ) (h : PPTChoiPositive X) :
    PPTChoiPositive (relabelChoi a b X) := by
  refine ⟨h.1.submatrix _,?_⟩
  change (relabelChoi a b (ptWord X)).PosSemidef
  exact h.2.submatrix (a.prodCongr b)

theorem activation_prepend_nonzero_support {n : ℕ} (H : Fin (n+1)→Type)
    [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
    (F : DependentBlockMaps H)
    (X : Matrix (A×H 0) (A×H 0) ℂ) (hx : PPTChoiPositive X) (xnz : X≠0)
    (fs : ∀ i j : Fin (n+1), j.val≠i.val+1 → F i j=0)
    (fn : ∀ i j : Fin (n+1), j.val=i.val+1 → J (F i j)≠0)
    (fc : ∀ i j : Fin (n+1), PPTChoiPositive (J (F i j))) :
    let T := prependTypes A H
    letI _ := prependFintype A H
    letI _ := prependDecidableEq A H
    let P := prependForwardMaps H F (mapFromChoi X)
    (∀ i j : Fin (n+2), j.val≠i.val+1 → P i j=0) ∧
    (∀ i j : Fin (n+2), j.val=i.val+1 → J (P i j)≠0) ∧
    (∀ i j : Fin (n+2), PPTChoiPositive (J (P i j))) := by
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
      | zero => rw [prependForwardMaps_zero_zero,choi_linear_zero]; exact activationPPTLink_zeros _ _
      | succ j =>
        by_cases h : j=0
        · subst j; rw [prependForwardMaps_zero_one,choi_mapFromChoi]; exact hx
        · rw [prependForwardMaps_zero_succ_ne H F _ j h,choi_linear_zero]; exact activationPPTLink_zeros _ _
    | succ i =>
      cases j using Fin.cases with
      | zero => rw [prependForwardMaps_succ_zero,choi_linear_zero]; exact activationPPTLink_zeros _ _
      | succ j => rw [prependForwardMaps_succ_succ]; exact fc i j

theorem activationPPTChain_length_pos {n : ℕ} {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {X : Matrix (A×B) (A×B) ℂ} (h : ActivationComplexPPTChain n A B X) : 0<n := by cases h <;> omega

theorem activation_nonseparable_chain_indexed {n : ℕ} {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {X : Matrix (A×B) (A×B) ℂ} (h : ActivationComplexPPTChain n A B X) (hns : ¬productSeparable X) :
    Nonempty (ActivationIndexedLinkCertificate n X) := by
  induction h with
  | @one A B fA fB dA dB nA nB X hp =>
    have nz : X≠0 := fun z => hns (z ▸ productSeparable_zero)
    let H : Fin 1→Type := fun _ => B
    letI fH (i : Fin 1) : Fintype (H i) := fB
    letI dH (i : Fin 1) : DecidableEq (H i) := dB
    let F : DependentBlockMaps H := fun _ _ => 0
    let T := prependTypes A H
    letI fT := prependFintype A H
    letI dT := prependDecidableEq A H
    obtain ⟨s,z,c⟩ := activation_prepend_nonzero_support H F X hp nz
      (fun _ _ _ => rfl)
      (fun i j q => by have h0 := i.isLt; have h1 := j.isLt; omega)
      (fun i j => by rw [show F i j=0 from rfl,choi_linear_zero]; exact activationPPTLink_zeros _ _)
    have pos := nonzero_matrix_product_card_pos X nz
    refine ⟨⟨T,?_,Equiv.refl A,Equiv.refl B,prependForwardMaps H F (mapFromChoi X),s,z,c,?_⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact pos.1
      | succ j => exact pos.2
    · change J (prependForwardMaps H F (mapFromChoi X) 0 (Fin.succ 0))=_
      rw [prependForwardMaps_zero_one,choi_mapFromChoi]
      rfl
  | @cons n A D B fA fD fB dA dD dB nA nD nB X Y hx hy ih =>
    have len := activationPPTChain_length_pos hy
    have yns : ¬productSeparable Y := fun h => hns (productSeparable_entryContract_left _ _ hx.1 h)
    have xnz : X≠0 := by
      intro z
      apply hns
      rw [z]
      have eq : entryContract (0:Matrix (A×D) (A×D) ℂ) Y=0 := by ext i j; simp [entryContract]
      rw [eq]
      exact productSeparable_zero
    obtain ⟨S⟩ := ih yns
    let H := S.H
    letI fH := S.instF
    letI dH := S.instD
    let T := prependTypes A H
    letI fT := prependFintype A H
    letI dT := prependDecidableEq A H
    let X' := relabelChoi (Equiv.refl A) S.a X
    have xp := activation_relabelChoi_PPTLink (Equiv.refl A) S.a X hx
    have x' : X'≠0 := fun z => xnz ((relabelChoi_zero_iff (Equiv.refl A) S.a X).mp z)
    obtain ⟨s,z,c⟩ := activation_prepend_nonzero_support H S.F X' xp x' S.support S.nonzero S.cert
    refine ⟨⟨T,?_,Equiv.refl A,S.b,prependForwardMaps H S.F (mapFromChoi X'),s,z,c,?_⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact (nonzero_matrix_product_card_pos X xnz).1
      | succ i => exact S.inhabited_blocks i
    · change J (dependentBlockPow T (prependForwardMaps H S.F (mapFromChoi X')) n
        0 (Fin.last n).succ) = _
      have ne : n=(n-1)+1 := by omega
      have e := prepend_corner_power H S.F (mapFromChoi X') (n-1) (Fin.last n)
      rw [← ne] at e
      rw [e,entryContract_from_Choi,choi_mapFromChoi,S.power]
      exact relabelChoi_entryContract (Equiv.refl A) S.a S.b X Y

#print axioms activation_nonseparable_chain_indexed
end
end LeanSuite.PPTSlot
