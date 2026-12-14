import Suite.PPTV24QuantLocalGroupAlignment
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype D]
local notation "V" => D→ℂ
local notation "Q" => (I×J)×D
local notation "M" => Matrix Q Q ℂ

def quantSlotEmbed (i : I) (j : J) (w : V) : Q→ℂ :=
  fun p=>if p.1=(i,j) then w p.2 else 0

def quantSlotFlatten (z : I→J→V) : Q→ℂ := fun p=>z p.1.1 p.1.2 p.2

theorem quantSlotEmbed_eval (z : I→J→V) (i : I) (j : J) (w : V) :
    slotEvaluation (quantSlotFlatten z) (quantSlotEmbed i j w)=slotEvaluation (z i j) w := by
  unfold slotEvaluation dotProduct
  rw [Fintype.sum_prod_type]
  have eq (a : I×J) :
      (∑ d,star (z a.1 a.2 d)*quantSlotEmbed i j w (a,d))=
        if a=(i,j) then ∑ d,star (z i j d)*w d else 0 := by
    by_cases h : a=(i,j)
    · subst a
      simp [quantSlotEmbed]
    · simp [quantSlotEmbed,h]
  change (∑ a : I×J,∑ d,star (z a.1 a.2 d)*quantSlotEmbed i j w (a,d))=_
  simp_rw [eq]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  rfl

def quantLocalSwitchGram (w : I→J→V) (r : I→V) (s : J→V) (i0 : I) (j0 : J) : M :=
  let L : I→J→Q→ℂ := fun i j=>quantSlotEmbed i j (w i j)-quantSlotEmbed i j0 (w i j)
  let R : I→J→Q→ℂ := fun i j=>quantSlotEmbed i j (w i j)-quantSlotEmbed i0 j (w i j)
  let E : I→Q→ℂ := fun i=>quantSlotEmbed i j0 (r i)
  let F : J→Q→ℂ := fun j=>quantSlotEmbed i0 j (s j)
  (∑ i,∑ j,pairOuter (L i j) (L i j))+(∑ i,∑ j,pairOuter (R i j) (R i j))+
    (∑ i,pairOuter (E i) (E i))+(∑ j,pairOuter (F j) (F j))

theorem slotForm_sum {E K : Type} [Fintype E] [Fintype K]
    (X : K→Matrix E E ℂ) (z : E→ℂ) :
    form (∑ i,X i) z z = ∑ i,form (X i) z z := by
  have h : (∑ i,X i)*ᵥz=∑ i,X i*ᵥz := by
    funext e
    simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Matrix.sum_apply,Finset.sum_mul]
    exact Finset.sum_comm
  change star z ⬝ᵥ ((∑ i,X i)*ᵥz)=_
  rw [h]
  exact slotEvaluation_sum z (fun i=>X i*ᵥz)

theorem slotForm_add {E : Type} [Fintype E] (X Y : Matrix E E ℂ) (z : E→ℂ) :
    form (X+Y) z z=form X z z+form Y z z := by
  simp only [form,Matrix.add_mulVec,dotProduct_add]

theorem slotForm_projector_real {E : Type} [Fintype E] (x z : E→ℂ) :
    (form (pairOuter x x) z z).re=‖slotEvaluation z x‖^2 := by
  rw [pairOuter_form]
  change (slotEvaluation z x*star (slotEvaluation z x)).re=_
  simp [Complex.mul_conj,Complex.sq_norm]

theorem quantLocalSwitchGram_exact (z : I→J→V) (w : I→J→V) (r : I→V) (s : J→V)
    (i0 : I) (j0 : J) :
    (form (quantLocalSwitchGram w r s i0 j0) (quantSlotFlatten z) (quantSlotFlatten z)).re =
      localSlotGroupSwitch z w r s i0 j0 := by
  simp only [quantLocalSwitchGram,localSlotGroupSwitch,slotForm_add,slotForm_sum,Complex.add_re,
    Complex.re_sum,slotForm_projector_real,slotEvaluation_sub_vec,quantSlotEmbed_eval,slotEvaluation_sub]

#print axioms quantLocalSwitchGram_exact
end
end LeanSuite.PPTSlot
