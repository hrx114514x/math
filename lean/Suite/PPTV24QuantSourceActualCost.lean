import Suite.PPTV24QuantSourceArrays
import Suite.PPTV24QuantTensorCost
import Suite.PPTV24QuantSourceArraySupport
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
variable {A P : Type} {k s : ℕ} [Fintype A]
local notation "X" => QuantTestAssignment P k
local notation "I" => QuantSlot k
local notation "O" => QuantChoice k s
local notation "D" => (I→A)

theorem quant_source_choice_cost_off_mark (W : Matrix A A ℂ)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (e : ℝ) (e1 : e≤1)
    (ax : (form W x x).re≤1) (err : ∀ p,(form W (quantTestDefect x u p) (quantTestDefect x u p)).re≤e)
    (p : X) (c : O) (r : I) (off : r≠quantChoiceSlot c) :
    (form W (quantChoiceWord x u p c r) (quantChoiceWord x u p c r)).re≤1 := by
  by_cases h : r.1=c.1
  · have n : r.2≠c.2.1 := fun hh=>off (Prod.ext h hh)
    by_cases lt : r.2<c.2.1
    · simpa [quantChoiceWord,h,telescopingSlotWord,lt] using (err (p (c.1,r.2))).trans e1
    · simpa [quantChoiceWord,h,telescopingSlotWord,lt,n] using ax
  · simpa [quantChoiceWord,h] using ax

theorem quant_source_choice_cost_any (W : Matrix A A ℂ)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (e K : ℝ) (e1 : e≤1) (K1 : 1≤K)
    (ax : (form W x x).re≤1) (err : ∀ p,(form W (quantTestDefect x u p) (quantTestDefect x u p)).re≤e)
    (arb : ∀ p j,(form W (u p j) (u p j)).re≤K)
    (p : X) (c : O) (r : I) :
    (form W (quantChoiceWord x u p c r) (quantChoiceWord x u p c r)).re≤K := by
  by_cases h : r=quantChoiceSlot c
  · subst r
    simpa only [quantChoiceSlot,quant_choice_word_marks_given_occurrence] using arb (p (c.1,c.2.1)) c.2.2
  · exact (quant_source_choice_cost_off_mark W x u e e1 ax err p c r h).trans K1

def quantSourceGroupSlots (k : ℕ) (g : QuantGroup) : Finset (QuantSlot k) :=
  (Finset.univ : Finset (Fin k)).map ⟨fun i=>(g,i),fun _ _ h=>congrArg Prod.snd h⟩

theorem quant_source_groupSlots_mem (g : QuantGroup) (r : I) :
    r∈quantSourceGroupSlots k g ↔ r.1=g := by
  rcases r with ⟨a,i⟩
  simp [quantSourceGroupSlots,Prod.mk.injEq,eq_comm]

theorem quant_source_groupSlots_card (g : QuantGroup) : (quantSourceGroupSlots k g).card=k := by
  simp [quantSourceGroupSlots]

theorem quant_source_defect_squared_cost_actual (W : Matrix A A ℂ) (pW : W.PosSemidef)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (e K : ℝ) (e0 : 0≤e) (e1 : e≤1) (K1 : 1≤K)
    (ax : (form W x x).re≤1)
    (err : ∀ p,(form W (quantTestDefect x u p) (quantTestDefect x u p)).re≤e)
    (arb : ∀ p j,(form W (u p j) (u p j)).re≤K)
    (w : QuantSourceChoice P k s) (q : X) (g : QuantGroup) (ne : w.2.1≠g) :
    (form (tensorProductMatrix (fun _ : I=>W)) (quantSourceDefectVec x u w q g)
      (quantSourceDefectVec x u w q g)).re≤K*e^k := by
  classical
  let b : Finset I := {quantChoiceSlot w.2}
  let d := quantSourceGroupSlots k g
  have dis : Disjoint b d := by
    apply Finset.disjoint_left.mpr
    intro r hr hd
    have hh : r=quantChoiceSlot w.2 := Finset.mem_singleton.mp hr
    exact ne ((congrArg Prod.fst hh).symm.trans ((quant_source_groupSlots_mem g r).mp hd))
  have E := quantCost_ordinary_and_defect W pW (quantChoiceDefectWord x u w.1 q w.2 g) b d dis e K e0
    (zero_le_one.trans K1)
    (fun r rb=>by
      have rn : r.1≠g := fun rr=>Finset.disjoint_left.mp dis rb ((quant_source_groupSlots_mem g r).2 rr)
      simpa [quantChoiceDefectWord,rn] using quant_source_choice_cost_any W x u e K e1 K1 ax err arb w.1 w.2 r)
    (fun r rd=>by
      have rg := (quant_source_groupSlots_mem g r).mp rd
      simpa [quantChoiceDefectWord,rg] using err (q r))
    (fun r rb rd=>by
      have rn : r.1≠g := fun rr=>rd ((quant_source_groupSlots_mem g r).2 rr)
      have rs : r≠quantChoiceSlot w.2 := fun rr=>rb (Finset.mem_singleton.mpr rr)
      simpa [quantChoiceDefectWord,rn] using quant_source_choice_cost_off_mark W x u e e1 ax err w.1 w.2 r rs)
  simpa only [quantSourceDefectVec,b,d,Finset.card_singleton,pow_one,quant_source_groupSlots_card] using E

#print axioms quant_source_defect_squared_cost_actual
end
end LeanSuite.PPTSlot

