import Suite.PPTV24QuantSourceArrays
namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {A P : Type} {k s : ℕ}
local notation "X" => QuantTestAssignment P k
local notation "I" => QuantSlot k
local notation "D" => (QuantSlot k→A)

def quantReplaceGroup (w : I→A→ℂ) (g : QuantGroup) (v : Fin k→A→ℂ) (r : I) : A→ℂ :=
  if r.1=g then v r.2 else w r

def quantOutsideGroupProduct (w : I→A→ℂ) (g : QuantGroup) (d : D) : ℂ :=
  ∏ j ∈ (Finset.univ : Finset QuantGroup).erase g, ∏ i : Fin k,w (j,i) (d (j,i))

theorem quant_replace_group_exact_product (w : I→A→ℂ) (g : QuantGroup) (v : Fin k→A→ℂ) (d : D) :
    tensorProductVec (quantReplaceGroup w g v) d =
    quantOutsideGroupProduct w g d*tensorProductVec v (fun i=>d (g,i)) := by
  unfold tensorProductVec quantOutsideGroupProduct
  rw [Fintype.prod_prod_type,←Finset.prod_erase_mul _ _ (Finset.mem_univ g)]
  have outside :
      (∏ j ∈ (Finset.univ : Finset QuantGroup).erase g,∏ i : Fin k,quantReplaceGroup w g v (j,i) (d (j,i)))=
      ∏ j ∈ (Finset.univ : Finset QuantGroup).erase g,∏ i : Fin k,w (j,i) (d (j,i)) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [quantReplaceGroup,(Finset.mem_erase.mp hj).1]
  rw [outside]
  simp [quantReplaceGroup]

theorem quant_double_word_swap (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (p q : X) (c e : QuantChoice k s) (ce : c.1≠e.1) :
    quantPairChoiceWord x u p q c e=quantPairChoiceWord x u q p e c := by
  funext r
  by_cases rc : r.1=c.1
  · have re : r.1≠e.1 := fun h=>ce (rc.symm.trans h)
    simp [quantPairChoiceWord,rc,re,ce,ce.symm]
  · by_cases re : r.1=e.1
    · simp [quantPairChoiceWord,rc,re,ce,ce.symm]
    · simp [quantPairChoiceWord,quantChoiceWord,rc,re]

theorem quant_double_choice_replaces_group (x : A→ℂ) (u : P→Fin s→A→ℂ) (p q : X)
    (c e : QuantChoice k s) (ce : c.1≠e.1) :
    quantPairChoiceWord x u p q c e =
      quantReplaceGroup (quantChoiceWord x u p c) e.1
       (telescopingSlotWord x (fun i=>quantTestDefect x u (q (e.1,i))) e.2.1 (u (q (e.1,e.2.1)) e.2.2)) := by
  funext r
  by_cases rc : r.1=c.1
  · have re : r.1≠e.1 := fun h=>ce (rc.symm.trans h)
    simp [quantPairChoiceWord,quantReplaceGroup,rc,re,ce,ce.symm]
  · by_cases re : r.1=e.1
    · simp [quantPairChoiceWord,quantReplaceGroup,quantChoiceWord,rc,re,ce,ce.symm]
    · simp [quantPairChoiceWord,quantReplaceGroup,quantChoiceWord,rc,re,ce,ce.symm]

theorem quant_source_sum_out_other_group (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (w : QuantSourceChoice P k s) (q : X) (g : QuantGroup) (ne : w.2.1≠g) :
    (∑ r : Fin k,∑ j : Fin s,quantSourceDoubleVec x u w (q,(g,r,j)))=
      quantSourceSingleVec x u w-quantSourceDefectVec x u w q g := by
  funext d
  simp only [Finset.sum_apply,Pi.sub_apply]
  let F := quantChoiceWord x u w.1 w.2
  let H (r : Fin k) := quantTestDefect x u (q (g,r))
  let Y (r : Fin k) (j : Fin s) := u (q (g,r)) j
  let G (h : Fin k→A→ℂ) := tensorProductVec h (fun i=>d (g,i))
  let C := quantOutsideGroupProduct F g d
  have Fg : quantReplaceGroup F g (fun _=>x)=F := by
    funext r
    by_cases eq : r.1=g
    · have rc : r.1≠w.2.1 := fun e=>ne (e.symm.trans eq)
      simp [quantReplaceGroup,eq,F,quantChoiceWord,rc,ne.symm]
    · simp [quantReplaceGroup,eq]
  have all (r : Fin k) (j : Fin s) :
      quantSourceDoubleVec x u w (q,(g,r,j)) d=C*G (telescopingSlotWord x H r (Y r j)) := by
    unfold quantSourceDoubleVec
    rw [quant_double_choice_replaces_group x u w.1 q w.2 (g,r,j) ne,quant_replace_group_exact_product]
  have cS : quantSourceSingleVec x u w d=C*G (fun _=>x) := by
    have h := quant_replace_group_exact_product F g (fun _=>x) d
    rwa [Fg] at h
  have cE : quantSourceDefectVec x u w q g d=C*G H := by
    unfold quantSourceDefectVec
    have eq : quantChoiceDefectWord x u w.1 q w.2 g=quantReplaceGroup F g H := by
      funext r
      by_cases he : r.1=g
      · have e : (g,r.2)=r := Prod.ext he.symm rfl
        simp [quantChoiceDefectWord,quantReplaceGroup,he,H,e]
      · simp [quantChoiceDefectWord,quantReplaceGroup,he,F]
    rw [eq]
    exact quant_replace_group_exact_product F g H d
  have telesc : (∑ r : Fin k,∑ j : Fin s,G (telescopingSlotWord x H r (Y r j)))=
      G (fun _=>x)-G H := by
    have h := finite_group_actual_occurrence_telescope x Y H (fun _=>rfl)
    have ev := congrFun h (fun i=>d (g,i))
    exact (by simpa only [Pi.sub_apply,Finset.sum_apply,G] using ev.symm)
  simp_rw [all,←Finset.mul_sum,telesc,cS,cE]
  ring

#print axioms quant_source_sum_out_other_group
end
end LeanSuite.PPTSlot

