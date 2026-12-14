import Suite.FranklV22YZLateS30LiteralPrefix

namespace FranklV22YZLateS30LiteralPrefix
open Real Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawAccount (flatMass oneMean)
open FranklV10MaskedConstants (bitEntropy)

variable {Ω P C : Type*} [Fintype Ω] [Fintype P] [Fintype C]

theorem common_fibre_expectation (law : Ω→ℝ) (common : Ω→C) (defaultWord : Ω)
    (L0 : ∀ x,0≤law x) (L1 : ∑ x,law x=1) (f : Ω→ℝ) :
    (∑ c,commonMass law common c*(∑ x,commonLaw law common defaultWord c x*f x))=
      ∑ x,law x*f x := by
  obtain ⟨_,_,_,_,_,P⟩ := common_law_exact_factor law common defaultWord L0 L1
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Finset.sum_mul]
  change (∑ c,flatMass (commonMass law common) (commonLaw law common defaultWord) (c,x))*f x=_
  rw [P]

theorem original_total_omission_from_prefix_forecast (law : Ω→ℝ) (pre : Ω→P)
    (isOmitted : Ω→Bool) (N0 : ∀ x,0≤law x) :
    (∑ x,law x*forecast law pre isOmitted (pre x))=∑ x,if isOmitted x=true then law x else 0 := by
  classical
  have T := exact_common_prefix_tower law pre isOmitted (fun _=>()) () N0
  simpa [commonJoint,bitMass,Function.comp_apply] using T

theorem original_labelled_mean_is_total_omission (law : Ω→ℝ) (pre : Ω→P)
    (isOmitted : Ω→Bool) (common : Ω→C) (defaultWord : Ω)
    (N0 : ∀ x,0≤law x) (N1 : ∑ x,law x=1) :
    (∑ c,commonMass law common c*oneMean (commonLaw law common defaultWord)
      (fun _ x=>forecast law pre isOmitted (pre x)) c)=∑ x,if isOmitted x=true then law x else 0 := by
  classical
  exact (common_fibre_expectation law common defaultWord N0 N1
    (fun x=>forecast law pre isOmitted (pre x))).trans
      (original_total_omission_from_prefix_forecast law pre isOmitted N0)

theorem original_labelled_entropy_is_prefix_entropy (law : Ω→ℝ) (pre : Ω→P)
    (isOmitted : Ω→Bool) (common : Ω→C) (defaultWord : Ω)
    (N0 : ∀ x,0≤law x) (N1 : ∑ x,law x=1) :
    (∑ c,commonMass law common c*(∑ x,commonLaw law common defaultWord c x*
      bitEntropy (forecast law pre isOmitted (pre x))))=
      ∑ x,law x*bitEntropy (forecast law pre isOmitted (pre x)) :=
  common_fibre_expectation law common defaultWord N0 N1
    (fun x=>bitEntropy (forecast law pre isOmitted (pre x)))

end FranklV22YZLateS30LiteralPrefix
#print axioms FranklV22YZLateS30LiteralPrefix.original_labelled_mean_is_total_omission
#print axioms FranklV22YZLateS30LiteralPrefix.original_labelled_entropy_is_prefix_entropy

namespace FranklV22YZLateS30LiteralPrefix
open Real Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawPayments
  (bernReceipt bernReceipt_nonnegative bernSupport countReceiptInfo countReceiptInfo_nonnegative)

section OutputReceipt
variable {Ω A P J : Type*} [Fintype Ω] [Fintype A] [Fintype J]

/-- Receiving entropy on the actual fine record, with native forecast
on the coarse prefix of a word known to belong to the original support.
The support proof applies even when either next-bit prediction is 0 or 1. -/
theorem output_word_receipt_nonnegative
    (law : Ω→ℝ) (orig : A→ℝ) (output : Ω→A) (pre : A→P) (bit : A→Bool)
    (fine : Ω→J) (trace : J→P) (L0 : ∀ x,0≤law x) (O0 : ∀ x,0<orig x)
    (Tr : ∀ x, pre (output x)=trace (fine x)) :
    0≤bernReceipt (prefixMass law fine) (forecast law fine (bit ∘ output))
      (fun j=>forecast orig pre bit (trace j)) := by
  refine bernReceipt_nonnegative _ _ _ ?_ ?_
  · intro j
    rw [prefixMass_split law fine (bit ∘ output) j]
    exact add_nonneg (bitMass_nonneg law fine _ j true L0) (bitMass_nonneg law fine _ j false L0)
  · intro j J0
    refine ⟨forecast_domain law fine _ j L0,forecast_domain orig pre bit _ (fun x=>(O0 x).le),?_,?_⟩
    · intro H
      have Hp : 0<bitMass law fine (bit ∘ output) j true := by
        simpa only [zero_mul] using (lt_div_iff₀ J0).mp H
      obtain ⟨x,fx,bx⟩ := has_bit_witness Hp
      have P : pre (output x)=trace j := by rw [Tr,fx]
      have W := prefixMass_positive_of_word orig pre O0 (output x)
      rw [P] at W
      exact (omit_witness_iff O0 W).2 ⟨output x,P,bx⟩
    · intro H
      have Hp : bitMass law fine (bit ∘ output) j true<prefixMass law fine j :=
        (div_lt_one J0).mp H
      have E := prefixMass_split law fine (bit ∘ output) j
      have Hm : 0<bitMass law fine (bit ∘ output) j false := by linarith only [Hp,E]
      obtain ⟨x,fx,bx⟩ := has_bit_witness Hm
      have P : pre (output x)=trace j := by rw [Tr,fx]
      have W := prefixMass_positive_of_word orig pre O0 (output x)
      rw [P] at W
      exact (present_witness_iff O0 W).2 ⟨output x,P,bx⟩

end OutputReceipt

section Pooled
variable {G P Ω K : Type*} [DecidableEq G] [DecidableEq P]
  [Fintype P] [Fintype Ω] [Fintype K]

/-- Each pooled output remains an original word by iterated union
closure. The actual arities 2 and 3 use one and two remaining arms. -/
def originalPooledWord {F : Finset (Finset G)} (UC : ∀ a∈F,∀ b∈F,a∪b∈F)
    (first : OriginalWord F) (rest : List (OriginalWord F)) : OriginalWord F :=
  rest.foldl (fun x y=>⟨x.val∪y.val,UC x.val x.property y.val y.property⟩) first

theorem original_pooled_prefix_receipt_nonnegative (F : Finset (Finset G))
    (FN : F.Nonempty) (UC : ∀ a∈F,∀ b∈F,a∪b∈F)
    (places : P→G) (i : G) (law : Ω→ℝ) (L0 : ∀ x,0≤law x)
    (first : Ω→OriginalWord F) (rest : Ω→List (OriginalWord F)) (countPre : Ω→K) :
    let out := fun x=>originalPooledWord UC (first x) (rest x)
    let fine := fun x=>(countPre x,originalPrefix places (out x))
    0≤bernReceipt (prefixMass law fine) (forecast law fine (originalOmitBit i ∘ out))
      (fun j=>originalNativeOmission (F:=F) places i j.2) := by
  have P0 : ∀ x : OriginalWord F,0<originalUniform x := by
    intro x
    exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr FN))
  exact output_word_receipt_nonnegative law originalUniform
    (fun x=>originalPooledWord UC (first x) (rest x)) (originalPrefix places) (originalOmitBit i)
    (fun x=>(countPre x,originalPrefix places (originalPooledWord UC (first x) (rest x))))
    Prod.snd L0 P0 (fun _=>rfl)

end Pooled

section CountInformation
variable {Ω J T : Type*} [Fintype Ω] [Fintype J] [Fintype T]

noncomputable def categoryMass (law : Ω→ℝ) (pre : Ω→J) (count : Ω→T)
    (j : J) (t : T) : ℝ := by
  classical
  exact ∑ x,if pre x=j ∧ count x=t then law x else 0

noncomputable def categoryPosterior (law : Ω→ℝ) (pre : Ω→J) (count : Ω→T)
    (fallback : T) (j : J) (t : T) : ℝ := by
  classical
  exact if prefixMass law pre j=0 then (if t=fallback then 1 else 0)
    else categoryMass law pre count j t/prefixMass law pre j

theorem categoryMass_nonnegative (law : Ω→ℝ) (pre : Ω→J) (count : Ω→T)
    (N0 : ∀ x,0≤law x) (j : J) (t : T) : 0≤categoryMass law pre count j t := by
  classical
  unfold categoryMass
  exact Finset.sum_nonneg fun x _=>by split <;> simp [N0 x]

theorem categoryMass_total (law : Ω→ℝ) (pre : Ω→J) (count : Ω→T)
    (j : J) : (∑ t,categoryMass law pre count j t)=prefixMass law pre j := by
  classical
  unfold categoryMass prefixMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases H : pre x=j <;> simp [H]

theorem categoryPosterior_nonneg (law : Ω→ℝ) (pre : Ω→J) (count : Ω→T)
    (N0 : ∀ x,0≤law x) (fallback : T) (j : J) (t : T) :
    0≤categoryPosterior law pre count fallback j t := by
  classical
  unfold categoryPosterior
  split
  · split <;> norm_num
  · apply div_nonneg (categoryMass_nonnegative law pre count N0 j t)
    rw [←categoryMass_total law pre count j]
    exact Finset.sum_nonneg fun s _=>categoryMass_nonnegative law pre count N0 j s

theorem categoryPosterior_total (law : Ω→ℝ) (pre : Ω→J) (count : Ω→T)
    (fallback : T) (j : J) : (∑ t,categoryPosterior law pre count fallback j t)=1 := by
  classical
  by_cases H : prefixMass law pre j=0
  · simp [categoryPosterior,H]
  · simp only [categoryPosterior,H,if_false,←Finset.sum_div,categoryMass_total]
    exact div_self H

/-- Literal conditional count information I(K_i;poolPrefix | K_prefix,
pool bit) in its expected posterior KL form. Coarse support follows
from the actual fine-prefix projection, not a chosen mass lower bound. -/
theorem actual_count_conditional_information_nonnegative {C : Type*} [Fintype C]
    (law : Ω→ℝ) (fine : Ω→J) (forget : J→C) (count : Ω→T) (fallback : T)
    (L0 : ∀ x,0≤law x) :
    0≤countReceiptInfo (prefixMass law fine)
      (categoryPosterior law fine count fallback)
      (fun j=>categoryPosterior law (forget ∘ fine) count fallback (forget j)) := by
  classical
  apply countReceiptInfo_nonnegative
  · intro j
    rw [←categoryMass_total law fine count j]
    exact Finset.sum_nonneg fun t _=>categoryMass_nonnegative law fine count L0 j t
  · intro j t
    exact categoryPosterior_nonneg law fine count L0 fallback j t
  · intro j t
    exact categoryPosterior_nonneg law (forget ∘ fine) count L0 fallback (forget j) t
  · intro j
    exact categoryPosterior_total law fine count fallback j
  · intro j
    exact categoryPosterior_total law (forget ∘ fine) count fallback (forget j)
  · intro j t H P
    have R : prefixMass law fine j≤prefixMass law (forget ∘ fine) (forget j) := by
      unfold prefixMass
      apply Finset.sum_le_sum
      intro x _
      by_cases Hx : fine x=j
      · simp [Hx,Function.comp_apply]
      · simp only [Hx,if_false]
        split <;> simp [L0 x]
    have C : 0<prefixMass law (forget ∘ fine) (forget j) := H.trans_le R
    have T : categoryMass law fine count j t≤categoryMass law (forget ∘ fine) count (forget j) t := by
      unfold categoryMass
      apply Finset.sum_le_sum
      intro x _
      by_cases Hx : fine x=j ∧ count x=t
      · simp [Hx.1,Hx.2,Function.comp_apply]
      · simp only [Hx,if_false]
        split <;> simp [L0 x]
    have Pos : 0<categoryMass law fine count j t := by
      unfold categoryPosterior at P
      simpa only [if_neg H.ne',zero_mul] using (lt_div_iff₀ H).mp
        (show 0<categoryMass law fine count j t/prefixMass law fine j by simpa only [if_neg H.ne'] using P)
    unfold categoryPosterior
    rw [if_neg C.ne']
    exact div_pos (Pos.trans_le T) C

end CountInformation
end FranklV22YZLateS30LiteralPrefix
#print axioms FranklV22YZLateS30LiteralPrefix.original_pooled_prefix_receipt_nonnegative
#print axioms FranklV22YZLateS30LiteralPrefix.actual_count_conditional_information_nonnegative
