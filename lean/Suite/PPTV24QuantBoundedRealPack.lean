import Suite.PPTV24QuantBoundedRealChain
import Suite.PPTV24QuantRealIndexedForward

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
local notation "J" => PPTChoi.choi

theorem quant_bounded_real_chain_pos {cap n : ℕ} {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {X : Matrix (A×B) (A×B) ℂ} (h : BoundedRealPPTChain cap n A B X) : 0<n := by cases h <;> omega

theorem quant_bounded_real_chain_indexed {cap n : ℕ} {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {X : Matrix (A×B) (A×B) ℂ} (h : BoundedRealPPTChain cap n A B X) (hns : ¬productSeparable X) :
    Nonempty (QuantRealIndexedForward cap n X) := by
  induction h with
  | one hp capA capB =>
    rename_i A B fA fB dA dB nA nB X
    have nz : X≠0 := fun z => hns (z ▸ productSeparable_zero)
    let H : Fin 1→Type := fun _ => B
    letI fH (i : Fin 1) : Fintype (H i) := fB
    letI dH (i : Fin 1) : DecidableEq (H i) := dB
    let F : DependentBlockMaps H := fun _ _ => 0
    let T := prependTypes A H
    letI fT := prependFintype A H
    letI dT := prependDecidableEq A H
    obtain ⟨s,z,c⟩ := quant_real_prepend_nonzero_support H F X hp nz
      (fun _ _ _ => rfl)
      (fun i j q => by have h0 := i.isLt; have h1 := j.isLt; omega)
      (fun i j => by rw [show F i j=0 from rfl,choi_linear_zero]; exact quant_real_PPT_link_zeros _ _)
    have pos := nonzero_matrix_product_card_pos X nz
    refine ⟨⟨T,?_,?_,Equiv.refl A,Equiv.refl B,prependForwardMaps H F (mapFromChoi X),s,z,c,?_⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact pos.1
      | succ j => exact pos.2
    · intro i
      cases i using Fin.cases with
      | zero => exact capA
      | succ j => exact capB
    · change J (prependForwardMaps H F (mapFromChoi X) 0 (Fin.succ 0))=_
      rw [prependForwardMaps_zero_one,choi_mapFromChoi]
      rfl
  | cons hx hy capA ih =>
    rename_i n A D B fA fD fB dA dD dB nA nD nB X Y
    have len := quant_bounded_real_chain_pos hy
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
    have xp := quant_real_relabel_link (Equiv.refl A) S.a X hx
    have x' : X'≠0 := fun z => xnz ((relabelChoi_zero_iff (Equiv.refl A) S.a X).mp z)
    obtain ⟨s,z,c⟩ := quant_real_prepend_nonzero_support H S.F X' xp x' S.support S.nonzero S.cert
    refine ⟨⟨T,?_,?_,Equiv.refl A,S.b,prependForwardMaps H S.F (mapFromChoi X'),s,z,c,?_⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact (nonzero_matrix_product_card_pos X xnz).1
      | succ i => exact S.inhabited_blocks i
    · intro i
      cases i using Fin.cases with
      | zero => exact capA
      | succ i => exact S.size i
    · change J (dependentBlockPow T (prependForwardMaps H S.F (mapFromChoi X')) n
        0 (Fin.last n).succ) = _
      have ne : n=(n-1)+1 := by omega
      have e := prepend_corner_power H S.F (mapFromChoi X') (n-1) (Fin.last n)
      rw [← ne] at e
      rw [e,entryContract_from_Choi,choi_mapFromChoi,S.power]
      exact relabelChoi_entryContract (Equiv.refl A) S.a S.b X Y

#print axioms quant_bounded_real_chain_indexed
end
end LeanSuite.PPTSlot
