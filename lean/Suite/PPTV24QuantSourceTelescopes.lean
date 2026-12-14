import Suite.PPTV24QuantSourceReplacements
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {A P : Type} {k s : ℕ}
local notation "X" => QuantTestAssignment P k
local notation "I" => QuantSlot k
local notation "D" => (I→A)
local notation "O" => Fin k×Fin s

def quantSourceGroupSumWord (x : A→ℂ) (u : P→Fin s→A→ℂ) (p : X)
    (g : QuantGroup) (i : Fin k×Fin s) : Fin k→A→ℂ :=
  telescopingSlotWord x (fun r=>quantTestDefect x u (p (g,r))) i.1 (u (p (g,i.1)) i.2)

def quantSourceFullDefectWord (x : A→ℂ) (u : P→Fin s→A→ℂ) (p : X)
    (g : QuantGroup) : Fin k→A→ℂ := fun i=>quantTestDefect x u (p (g,i))

def quantSourceAnchorTensor (x : A→ℂ) : D→ℂ :=
  tensorProductVec (fun _ : I=>x)

theorem quant_source_sum_group_on_background (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (p : X) (g : QuantGroup) (w : I→A→ℂ) :
    (∑ i : O,tensorProductVec (quantReplaceGroup w g (quantSourceGroupSumWord x u p g i)))=
    tensorProductVec (quantReplaceGroup w g (fun _=>x))-
    tensorProductVec (quantReplaceGroup w g (quantSourceFullDefectWord x u p g)) := by
  rw [Fintype.sum_prod_type]
  funext d
  simp only [Finset.sum_apply,Pi.sub_apply,quant_replace_group_exact_product]
  rw [←mul_sub]
  simp only [←Finset.mul_sum]
  congr 1
  have h := finite_group_actual_occurrence_telescope x (fun i=>u (p (g,i)))
    (quantSourceFullDefectWord x u p g) (fun _=>rfl)
  simpa only [Pi.sub_apply,Finset.sum_apply,quantSourceGroupSumWord,quantSourceFullDefectWord] using
    (congrFun h (fun i=>d (g,i))).symm

theorem quant_source_sum_single_eq_anchor_sub_defect (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (p : X) (g : QuantGroup) :
    (∑ i : O,quantSourceSingleVec x u (p,(g,i)))=
      quantSourceAnchorTensor x-
        tensorProductVec (quantReplaceGroup (fun _ : I=>x) g (quantSourceFullDefectWord x u p g)) := by
  have h := quant_source_sum_group_on_background x u p g (fun _=>x)
  have eq : quantReplaceGroup (fun _ : I=>x) g (fun _=>x)=(fun _ : I=>x) := by
    funext j
    simp [quantReplaceGroup]
  simpa only [quantSourceSingleVec,quantChoiceWord,quantReplaceGroup,quantSourceGroupSumWord,eq,
    quantSourceAnchorTensor] using h

theorem quant_source_replace_groups_comm (w : I→A→ℂ) (g h : QuantGroup) (ne : g≠h)
    (a b : Fin k→A→ℂ) :
    quantReplaceGroup (quantReplaceGroup w g a) h b=
    quantReplaceGroup (quantReplaceGroup w h b) g a := by
  funext j
  by_cases hg : j.1=g
  · have hh : j.1≠h := fun e=>ne (hg.symm.trans e)
    simp [quantReplaceGroup,hg,hh,ne]
  · simp [quantReplaceGroup,hg]

theorem quant_source_sum_double_eq_anchor_defects (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (p q : X) (g h : QuantGroup) (ne : g≠h) :
    (∑ i : O,∑ j : O,quantSourceDoubleVec x u (p,(g,i)) (q,(h,j))) =
      quantSourceAnchorTensor x -
      (tensorProductVec (quantReplaceGroup (fun _ : I=>x) g (quantSourceFullDefectWord x u p g))+
        tensorProductVec (quantReplaceGroup (fun _ : I=>x) h (quantSourceFullDefectWord x u q h))-
        tensorProductVec (quantReplaceGroup
          (quantReplaceGroup (fun _ : I=>x) h (quantSourceFullDefectWord x u q h)) g
          (quantSourceFullDefectWord x u p g))) := by
  let F (i : O) : I→A→ℂ := quantChoiceWord x u p (g,i)
  have H (i : O) :
      (∑ j : O,quantSourceDoubleVec x u (p,(g,i)) (q,(h,j)))=
        quantSourceSingleVec x u (p,(g,i))-
          tensorProductVec (quantReplaceGroup (F i) h (quantSourceFullDefectWord x u q h)) := by
    have e : quantReplaceGroup (F i) h (fun _=>x)=F i := by
      funext r
      by_cases rh : r.1=h
      · have rg : r.1≠g := fun rr=>ne (rr.symm.trans rh)
        simp [F,quantReplaceGroup,quantChoiceWord,rh,rg,ne.symm]
      · simp [quantReplaceGroup,rh]
    have hs (j : O) : quantSourceDoubleVec x u (p,(g,i)) (q,(h,j))=
        tensorProductVec (quantReplaceGroup (F i) h (quantSourceGroupSumWord x u q h j)) := by
      exact congrArg tensorProductVec (quant_double_choice_replaces_group x u p q (g,i) (h,j) ne)
    simp_rw [hs]
    rw [quant_source_sum_group_on_background,e]
    rfl
  simp only [H,Finset.sum_sub_distrib]
  rw [quant_source_sum_single_eq_anchor_sub_defect]
  have rs (i : O) :
      quantReplaceGroup (F i) h (quantSourceFullDefectWord x u q h)=
        quantReplaceGroup (quantReplaceGroup (fun _ : I=>x) h (quantSourceFullDefectWord x u q h)) g
          (quantSourceGroupSumWord x u p g i) :=
    quant_source_replace_groups_comm _ g h ne _ _
  simp only [rs]
  rw [quant_source_sum_group_on_background]
  have bg :
      quantReplaceGroup (quantReplaceGroup (fun _ : I=>x) h (quantSourceFullDefectWord x u q h)) g
          (fun _=>x)=quantReplaceGroup (fun _ : I=>x) h (quantSourceFullDefectWord x u q h) := by
    funext r
    by_cases hg : r.1=g
    · have hh : r.1≠h := fun rr=>ne (hg.symm.trans rr)
      simp [quantReplaceGroup,hg,hh,ne]
    · simp [quantReplaceGroup,hg]
  rw [bg]
  abel

#print axioms quant_source_sum_double_eq_anchor_defects
end
end LeanSuite.PPTSlot

