import Suite.PPTV24QuantSourceTelescopes
import Suite.PPTV24QuantSourceActualCost
import Suite.PPTV24QuantPairFormNearOne
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
variable {A P : Type} {k s : ℕ} [Fintype A]
local notation "X" => QuantTestAssignment P k
local notation "I" => QuantSlot k

theorem quant_source_full_group_defect_cost (W : Matrix A A ℂ)
    (pW : W.PosSemidef) (w : I→A→ℂ) (g : QuantGroup) (e : ℝ) (e0 : 0≤e)
    (hg : ∀ i,i.1=g→(form W (w i) (w i)).re≤e)
    (ho : ∀ i,i.1≠g→(form W (w i) (w i)).re≤1) :
    (form (tensorProductMatrix (fun _ : I=>W)) (tensorProductVec w) (tensorProductVec w)).re≤e^k := by
  have H := quantCost_ordinary_and_defect W pW w ∅ (quantSourceGroupSlots k g)
    (by simp) e 1 e0 zero_le_one (by simp)
    (fun i hi=>hg i ((quant_source_groupSlots_mem g i).mp hi))
    (fun i _ hi=>ho i (fun e=>hi ((quant_source_groupSlots_mem g i).mpr e)))
  simpa only [Finset.card_empty,pow_zero,one_mul,quant_source_groupSlots_card] using H

theorem quant_source_actual_full_defects_cost (W : Matrix A A ℂ) (pW : W.PosSemidef)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (e : ℝ) (e0 : 0≤e) (e1 : e≤1)
    (ax : (form W x x).re≤1)
    (err : ∀ p,(form W (quantTestDefect x u p) (quantTestDefect x u p)).re≤e)
    (p q : X) (g h : QuantGroup) (ne : g≠h) :
    let U := tensorProductMatrix (fun _ : I=>W)
    let d := tensorProductVec (quantReplaceGroup (fun _ : I=>x) g (quantSourceFullDefectWord x u p g))
    let d' := tensorProductVec (quantReplaceGroup (fun _ : I=>x) h (quantSourceFullDefectWord x u q h))
    let dd := tensorProductVec (quantReplaceGroup
        (quantReplaceGroup (fun _ : I=>x) h (quantSourceFullDefectWord x u q h)) g
        (quantSourceFullDefectWord x u p g))
    (form U d d).re≤e^k ∧ (form U d' d').re≤e^k ∧ (form U dd dd).re≤e^k := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply quant_source_full_group_defect_cost W pW _ g e e0
    · intro i hi
      simpa [quantReplaceGroup,hi,quantSourceFullDefectWord] using err (p (g,i.2))
    · intro i hi
      simpa [quantReplaceGroup,hi] using ax
  · apply quant_source_full_group_defect_cost W pW _ h e e0
    · intro i hi
      simpa [quantReplaceGroup,hi,quantSourceFullDefectWord] using err (q (h,i.2))
    · intro i hi
      simpa [quantReplaceGroup,hi] using ax
  · apply quant_source_full_group_defect_cost W pW _ g e e0
    · intro i hi
      simpa [quantReplaceGroup,hi,quantSourceFullDefectWord] using err (p (g,i.2))
    · intro i hi
      by_cases hj : i.1=h
      · simpa [quantReplaceGroup,hi,hj,ne.symm,quantSourceFullDefectWord] using (err (q (h,i.2))).trans e1
      · simpa [quantReplaceGroup,hi,hj] using ax

theorem quant_source_form_add_both_bound {D : Type} [Fintype D] [DecidableEq D]
    (W : Matrix D D ℂ) (p : W.PosSemidef) (a b : D→ℂ) (K H : ℝ)
    (k0 : 0≤K) (h0 : 0≤H) (hk : (form W a a).re≤K^2) (hh : (form W b b).re≤H^2) :
    (form W (a+b) (a+b)).re≤(K+H)^2 := by
  have ka := Real.sqrt_le_iff.mpr ⟨k0,hk⟩
  have hb := Real.sqrt_le_iff.mpr ⟨h0,hh⟩
  have x := (quantitative_form_Cauchy W p a b).trans (mul_le_mul ka hb (Real.sqrt_nonneg _) k0)
  have y := (quantitative_form_Cauchy W p b a).trans (mul_le_mul hb ka (Real.sqrt_nonneg _) h0)
  have xn := (Complex.abs_re_le_norm (form W a b)).trans x
  have yn := (Complex.abs_re_le_norm (form W b a)).trans y
  simp only [form,star_add,add_dotProduct,Matrix.mulVec_add,dotProduct_add,Complex.add_re] at *
  nlinarith only [hk,hh,(abs_le.mp xn).2,(abs_le.mp yn).2]

theorem quant_source_three_error_energy {D : Type} [Fintype D] [DecidableEq D]
    (W : Matrix D D ℂ) (p : W.PosSemidef) (a b c : D→ℂ) (K : ℝ) (k0 : 0≤K)
    (ha : (form W a a).re≤K^2) (hb : (form W b b).re≤K^2) (hc : (form W c c).re≤K^2) :
    (form W (a+b-c) (a+b-c)).re≤(3*K)^2 := by
  have h₁ := quant_source_form_add_both_bound W p a b K K k0 k0 ha hb
  have h₂ : (form W (-c) (-c)).re≤K^2 := by
    simpa only [form,star_neg,Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg] using hc
  have h := quant_source_form_add_both_bound W p (a+b) (-c) (K+K) K (add_nonneg k0 k0) k0 h₁ h₂
  rw [←sub_eq_add_neg] at h
  exact h.trans_eq (by ring)

#print axioms quant_source_actual_full_defects_cost
#print axioms quant_source_three_error_energy
end
end LeanSuite.PPTSlot

