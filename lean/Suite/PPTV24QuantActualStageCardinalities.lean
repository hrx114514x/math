import Suite.PPTV24GrowingSeedProjectedInitialization
import Suite.PPTV24QuantSourceGrowthDimension
import Mathlib.Data.Fintype.CardEmbedding

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

theorem quant_actual_initial_ordered_triples_size (B : Type) [Fintype B] [DecidableEq B] :
    Fintype.card (Fin 3↪Sym2 B)≤(Fintype.card B)^6 := by
  classical
  have A : Fintype.card (Sym2 B)≤(Fintype.card B)^2 := by
    have surj : Function.Surjective (Sym2.mk : B×B→Sym2 B) := by
      intro p
      exact Sym2.inductionOn p (fun a b=>⟨(a,b),rfl⟩)
    simpa only [Fintype.card_prod,pow_two] using Fintype.card_le_of_surjective _ surj
  have C := Fintype.card_le_of_injective (fun f : Fin 3↪Sym2 B=>(f : Fin 3→Sym2 B))
    (fun x y e=>Function.Embedding.ext_iff.mpr (fun z=>congrFun e z))
  rw [Fintype.card_fun,Fintype.card_fin] at C
  exact C.trans ((Nat.pow_le_pow_left A 3).trans_eq (by rw [←pow_mul]))

theorem quant_actual_next_assignments_size (P : Type) [Fintype P] :
    Fintype.card (QuantTestAssignment P 32)=(Fintype.card P)^128 := by
  simp [QuantTestAssignment,QuantSlot,QuantGroup,Fintype.card_fun,Fintype.card_prod]

theorem quant_actual_next_labels_size (P : Type) [Fintype P] (j : ℕ) :
    Fintype.card (QuantNewLabel P 32 (quantGrowthTestSize j))=
      Fintype.card (QuantTestAssignment P 32)*quantGrowthTestSize (j+1) := by
  rw [quant_new_labels_card,quant_actual_next_assignments_size,quantGrowthTestSize]
  rfl

theorem quant_actual_tensor_label_space_size (A : Type) [Fintype A] :
    Fintype.card (QuantSlot 32→A)=(Fintype.card A)^128 := by
  simp [QuantSlot,QuantGroup,Fintype.card_fun,Fintype.card_prod]

#print axioms quant_actual_initial_ordered_triples_size
#print axioms quant_actual_next_labels_size
end
end LeanSuite.PPTSlot
