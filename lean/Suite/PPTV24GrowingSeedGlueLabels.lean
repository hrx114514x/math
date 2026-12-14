import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Basic
namespace LeanSuite.PPTSlot
open Function
noncomputable section
variable {L α X : Type} [DecidableEq L]

def seedGlueTwoLabels (a b : L) (x y : α) (Z : {k : L // k≠a ∧ k≠b}→α) (k : L) : α :=
  if ea : k=a then x else if eb : k=b then y else Z ⟨k,ea,eb⟩

@[simp] theorem seedGlueTwoLabels_left (a b : L) (x y : α) (Z : {k : L // k≠a ∧ k≠b}→α) :
    seedGlueTwoLabels a b x y Z a=x := by simp [seedGlueTwoLabels]
@[simp] theorem seedGlueTwoLabels_right (a b : L) (ab : a≠b) (x y : α)
    (Z : {k : L // k≠a ∧ k≠b}→α) :
    seedGlueTwoLabels a b x y Z b=y := by simp [seedGlueTwoLabels,ab.symm]
@[simp] theorem seedGlueTwoLabels_other (a b : L) (x y : α) (Z : {k : L // k≠a ∧ k≠b}→α)
    (k : {k : L // k≠a ∧ k≠b}) :
    seedGlueTwoLabels a b x y Z k.1=Z k := by
  simp only [seedGlueTwoLabels,dif_neg k.2.1,dif_neg k.2.2]

theorem seed_glue_labels_exchange (a b : L) (ab : a≠b) (x y : α) (Z : {k : L // k≠a ∧ k≠b}→α) :
    seedGlueTwoLabels a b y x Z=seedGlueTwoLabels a b x y Z∘Equiv.swap a b := by
  funext k
  by_cases ea : k=a
  · subst k
    simp [Function.comp_apply,ab]
  · by_cases eb : k=b
    · subst k
      simp [Function.comp_apply,ab]
    · have e : Equiv.swap a b k=k := Equiv.swap_apply_of_ne_of_ne ea eb
      simp [Function.comp_apply,e,seedGlueTwoLabels,ea,eb]

theorem seed_glue_labels_preserved (a b : L) (ab : a≠b) (x : α) (Z : {k : L // k≠a ∧ k≠b}→α) :
    ∀ l, seedGlueTwoLabels a b x x Z (Equiv.swap a b l)=seedGlueTwoLabels a b x x Z l :=
  fun l=>(congrFun (seed_glue_labels_exchange a b ab x x Z) l).symm

theorem seed_glue_labels_continuous [TopologicalSpace X] [TopologicalSpace α]
    (a b : L) (x y : X→α) (Z : {k : L // k≠a ∧ k≠b}→X→α)
    (xc : Continuous x) (yc : Continuous y) (Zc : ∀ k,Continuous (Z k)) :
    ∀ k,Continuous (fun t=>seedGlueTwoLabels a b (x t) (y t) (fun k=>Z k t) k) := by
  intro k
  by_cases ea : k=a
  · subst k
    simpa using xc
  · by_cases eb : k=b
    · subst k
      simpa only [seedGlueTwoLabels,dif_neg ea,dif_pos rfl] using yc
    · simpa only [seedGlueTwoLabels,dif_neg ea,dif_neg eb] using Zc ⟨k,ea,eb⟩

#print axioms seed_glue_labels_exchange
#print axioms seed_glue_labels_continuous
end
end LeanSuite.PPTSlot
