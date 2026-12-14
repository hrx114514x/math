import Suite.PPTV23RationalizeChain
import Suite.PPTV24QuantSourcePT
import Suite.PPTV15ChainCompression

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

theorem quant_both_pt_psd_entries_real {A B : Type} [Fintype A] [Fintype B] {R : Matrix (A×B) (A×B) ℂ}
    (h : R.PosSemidef ∧ quantBothPT R) (a b : A×B) : star (R a b)=R a b := by
  have h₁ := congrFun (congrFun h.2.1 (b.1,a.2)) (a.1,b.2)
  have h₂ := congrFun (congrFun h.2.2 b) a
  have h₃ := congrFun (congrFun h.1.1 b) a
  change R a b=R (b.1,a.2) (a.1,b.2) at h₁
  change R (b.1,a.2) (a.1,b.2)=R b a at h₂
  exact h₃.trans (h₁.trans h₂).symm


theorem quant_real_ppt_link_of_psd_both_pt {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {R : Matrix (A×B) (A×B) ℂ}
    (h : R.PosSemidef) (p : quantBothPT R) : RealPPTLink R := by
  refine ⟨h,p.2,p.1,fun i j=>?_⟩
  have e := Complex.conj_eq_iff_im.mp (quant_both_pt_psd_entries_real ⟨h,p⟩ i j)
  exact Complex.ext rfl (by simpa using e)

inductive BoundedRealPPTChain (cap : ℕ) : (n : ℕ) → (A B : Type) → [Fintype A] → [Fintype B] →
    [DecidableEq A] → [DecidableEq B] → Matrix (A×B) (A×B) ℂ → Prop
  | one {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
      {X : Matrix (A×B) (A×B) ℂ} :
      RealPPTLink X → Fintype.card A≤cap → Fintype.card B≤cap → BoundedRealPPTChain cap 1 A B X
  | cons {n : ℕ} {A Q B : Type}
      [Fintype A] [Fintype Q] [Fintype B] [DecidableEq A] [DecidableEq Q] [DecidableEq B]
      [Nonempty A] [Nonempty Q] [Nonempty B]
      {X : Matrix (A×Q) (A×Q) ℂ} {Y : Matrix (Q×B) (Q×B) ℂ} :
      RealPPTLink X → BoundedRealPPTChain cap n Q B Y → Fintype.card A≤cap →
        BoundedRealPPTChain cap (n+1) A B (entryContract X Y)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {cap cap' n : ℕ}

theorem quant_bounded_chain_forget {X : Matrix (A×B) (A×B) ℂ}
    (hX : BoundedRealPPTChain cap n A B X) : RealPPTChain n A B X := by
  induction hX with
  | one hx _ _ => exact RealPPTChain.one hx
  | cons hx _ _ ih => exact RealPPTChain.cons hx ih

theorem quant_bounded_chain_mono {X : Matrix (A×B) (A×B) ℂ}
    (hX : BoundedRealPPTChain cap n A B X) (le : cap≤cap') :
    BoundedRealPPTChain cap' n A B X := by
  induction hX with
  | one hx hA hB => exact BoundedRealPPTChain.one hx (hA.trans le) (hB.trans le)
  | cons hx _ hA ih => exact BoundedRealPPTChain.cons hx ih (hA.trans le)

theorem quant_bounded_chain_endpoints {X : Matrix (A×B) (A×B) ℂ}
    (hX : BoundedRealPPTChain cap n A B X) :
    Fintype.card A≤cap ∧ Fintype.card B≤cap := by
  induction hX with
  | one _ hA hB => exact ⟨hA,hB⟩
  | cons _ _ hA ih => exact ⟨hA,ih.2⟩

theorem quant_real_ppt_chain_link {X : Matrix (A×B) (A×B) ℂ}
    (hX : RealPPTChain n A B X) : RealPPTLink X := by
  induction hX with
  | one h => exact h
  | cons h _ ih =>
    exact quant_real_ppt_link_of_psd_both_pt (entryContract_psd _ _ h.1 ih.1)
      (entryContract_both_pt_fixed _ _ h.2.2.1 ih.2.1)

theorem quant_real_ppt_link_nonneg_smul {X : Matrix (A×B) (A×B) ℂ}
    (hX : RealPPTLink X) (r : ℝ) (hr : 0≤r) : RealPPTLink ((r:ℂ)•X) :=
  quant_real_ppt_link_of_psd_both_pt (LeanSuite.GlueV10.real_smul_psd r hr hX.1)
    (quantBothPT_smul _ ⟨hX.2.2.1,hX.2.1⟩)

theorem quant_bounded_chain_nonneg_smul {X : Matrix (A×B) (A×B) ℂ}
    (hX : BoundedRealPPTChain cap n A B X) (r : ℝ) (hr : 0≤r) :
    BoundedRealPPTChain cap n A B ((r:ℂ)•X) := by
  cases hX with
  | one h hA hB => exact BoundedRealPPTChain.one (quant_real_ppt_link_nonneg_smul h r hr) hA hB
  | cons h hY hA =>
    rw [←entryContract_smul_left_actual]
    exact BoundedRealPPTChain.cons (quant_real_ppt_link_nonneg_smul h r hr) hY hA

variable {I : Type} [Fintype I] [DecidableEq I]
theorem quant_real_ppt_link_tensor {X : Matrix (A×B) (A×B) ℂ}
    (hX : RealPPTLink X) : RealPPTLink (partyTensorPower fun _ : I => X) := by
  apply quant_real_ppt_link_of_psd_both_pt (partyTensorPower_pos _ (fun _=>hX.1))
  exact ⟨by rw [ptLabel_partyTensorPower,hX.2.2.1],by rw [ptWord_partyTensorPower,hX.2.1]⟩

theorem quant_bounded_chain_tensor {X : Matrix (A×B) (A×B) ℂ}
    (hX : BoundedRealPPTChain cap n A B X) :
    BoundedRealPPTChain (cap^(Fintype.card I)) n (I→A) (I→B) (partyTensorPower fun _ : I=>X) := by
  induction hX with
  | one hx hA hB =>
    apply BoundedRealPPTChain.one (quant_real_ppt_link_tensor hx)
    · rw [Fintype.card_fun]
      exact Nat.pow_le_pow_left hA _
    · rw [Fintype.card_fun]
      exact Nat.pow_le_pow_left hB _
  | cons hx _ hA ih =>
    rw [tensor_entryContract]
    apply BoundedRealPPTChain.cons (quant_real_ppt_link_tensor hx) ih
    rw [Fintype.card_fun]
    exact Nat.pow_le_pow_left hA _

#print axioms quant_bounded_chain_tensor
#print axioms quant_bounded_chain_nonneg_smul
end
end LeanSuite.PPTSlot

