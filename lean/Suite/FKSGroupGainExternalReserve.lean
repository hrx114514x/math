import Suite.FKSRetainBudgetLaw
import Suite.FKSGroupGainReserveActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] [DecidableEq C]

def gainStaticRankReserve (i j : ℕ) : ℝ :=
  if min i j=2 then max (rankExcess i j-1) 0 else rankExcess i j

theorem gainStaticRankReserve_symm (i j : ℕ) :
    gainStaticRankReserve j i=gainStaticRankReserve i j := by
  have h : rankExcess j i=rankExcess i j := by unfold rankExcess; ring
  simp [gainStaticRankReserve,h,min_comm]

theorem gainStaticRankReserve_nonneg {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    0 ≤ gainStaticRankReserve i j := by
  unfold gainStaticRankReserve
  split
  · exact le_max_right _ _
  · exact rankExcess_nonneg hi hj

def gainExternalRankReserve (ed : E→Finset V) (label : E→C) (w : E→ℝ) (e f : E) : ℝ :=
  if label e ≠ label f ∧ 1 ≤ overlap ed e f then
    (gainStaticRankReserve (ed e).card (ed f).card*(w e*w f))/2 else 0

def gainExternalRankSpend (ed : E→Finset V) (label : E→C) (w : E→ℝ) (e f : E) : ℝ :=
  if mixedExternalBudget ed label e f then
    rankCredit (ed f).card*(w e*w f) else 0

def gainExternalIntersectionSpend (ed : E→Finset V) (label : E→C) (w : E→ℝ) (e f : E) : ℝ :=
  if mixedExternalBudget ed label e f ∧ 2 ≤ overlap ed e f then 2*(w e*w f) else 0

/-- The external clique budget funds both original credit patterns and
the stated static reserve simultaneously, without double spending. -/
theorem gain_external_budget_with_reserve (ed : E→Finset V) (label : E→C) (x : E→ℝ)
    (hmin : ∀ e,2 ≤ (ed e).card) (hx : ∀ e,0 ≤ x e) :
    let w := edgeMass ed x
    (∑ e,∑ f,(gainExternalRankReserve ed label w e f +
      gainExternalRankSpend ed label w e f + gainExternalIntersectionSpend ed label w e f)) ≤ 
      externalCost label ed x := by
  classical
  dsimp only
  let w := edgeMass ed x
  let R := gainExternalRankReserve ed label w
  let D := gainExternalRankSpend ed label w
  let I := gainExternalIntersectionSpend ed label w
  let A := externalOriented ed x label
  have hm (e : E) : 1 ≤ (ed e).card := le_trans (by decide) (hmin e)
  have hw (e : E) : 0 ≤ w e :=
    mul_nonneg (div_nonneg zero_le_one (rankFactor_pos (hm e)).le) (hx e)
  have Hcoeff (i j : ℕ) (o : ℝ) (hi : 1 ≤ i) (hj : 1 ≤ j) (ho : 1 ≤ o)
      (budget : ℝ) (hb : budget ≤ rankExcess i j) :
      budget+(if 2 ≤ o then 2 else 0) ≤ (2+rankExcess i j)*o-2 := by
    have hn := rankExcess_nonneg hi hj
    by_cases H : 2 ≤ o
    · rw [if_pos H]
      nlinarith only [hb,hn,mul_nonneg (show 0 ≤ 2+rankExcess i j by linarith)
        (sub_nonneg.mpr H)]
    · rw [if_neg H]
      nlinarith only [hb,mul_nonneg (show 0 ≤ 2+rankExcess i j by linarith)
        (sub_nonneg.mpr ho)]
  have Hmix (j : ℕ) (hj : 3 ≤ j) :
      gainStaticRankReserve 2 j + rankCredit j = rankExcess 2 j := by
    have Hm : min 2 j=2 := min_eq_left (by omega)
    unfold gainStaticRankReserve rankCredit
    rw [if_pos Hm]
    by_cases h : rankExcess 2 j ≤ 1
    · rw [max_eq_right (sub_nonpos.mpr h),min_eq_right h,zero_add]
    · have hh := le_of_not_ge h
      rw [max_eq_left (sub_nonneg.mpr hh),min_eq_left hh]
      ring
  have Hbase (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
      gainStaticRankReserve i j ≤ rankExcess i j := by
    unfold gainStaticRankReserve
    split
    · exact max_le (by linarith) (rankExcess_nonneg hi hj)
    · exact le_rfl
  have HP (e f : E) : R e f + D e f + I e f + (R f e + D f e + I f e) ≤ 
      A e f+A f e := by
    rw [show A e f+A f e=_ from external_pair_formula ed x label hm e f]
    have hsym : rankExcess (ed f).card (ed e).card =
        rankExcess (ed e).card (ed f).card := by unfold rankExcess; ring
    by_cases HC : label e ≠ label f ∧ 1 ≤ overlap ed e f
    · have HCs : label f ≠ label e ∧ 1 ≤ overlap ed f e := by
        rw [overlap_symm_eq]
        exact ⟨Ne.symm HC.1,HC.2⟩
      have HR : R e f + R f e = gainStaticRankReserve (ed e).card (ed f).card*(w e*w f) := by
        simp only [R,gainExternalRankReserve,if_pos HC,if_pos HCs,gainStaticRankReserve_symm]
        ring
      rw [if_pos HC]
      change _ ≤ ((2+rankExcess (ed e).card (ed f).card)*overlap ed e f-2)*(w e*w f)
      by_cases HB : mixedExternalBudget ed label e f
      · have HB' : ¬mixedExternalBudget ed label f e := by
          intro K
          unfold mixedExternalBudget at HB K
          omega
        have HD : D e f = rankCredit (ed f).card*(w e*w f) := if_pos HB
        have HD' : D f e = 0 := if_neg HB'
        have HI : I e f = (if 2 ≤ overlap ed e f then 2 else 0)*(w e*w f) := by
          unfold I gainExternalIntersectionSpend
          by_cases ho : 2 ≤ overlap ed e f <;> simp [HB,ho]
        have HI' : I f e = 0 := if_neg (fun h => HB' h.1)
        rw [HD,HD',HI,HI']
        have H := Hcoeff (ed e).card (ed f).card (overlap ed e f) (hm e) (hm f) HC.2
          (gainStaticRankReserve (ed e).card (ed f).card+rankCredit (ed f).card)
          (by rw [HB.1,Hmix _ HB.2.1])
        have HQ := mul_le_mul_of_nonneg_right H (mul_nonneg (hw e) (hw f))
        nlinarith only [HR,HQ]
      · by_cases HB' : mixedExternalBudget ed label f e
        · have HD : D e f = 0 := if_neg HB
          have HD' : D f e = rankCredit (ed e).card*(w e*w f) := by
            unfold D gainExternalRankSpend
            rw [if_pos HB',mul_comm (w f)]
          have HI : I e f = 0 := if_neg (fun h => HB h.1)
          have HI' : I f e = (if 2 ≤ overlap ed e f then 2 else 0)*(w e*w f) := by
            unfold I gainExternalIntersectionSpend
            rw [overlap_symm_eq]
            by_cases ho : 2 ≤ overlap ed e f <;> simp [HB',ho,mul_comm (w f)]
          rw [HD,HD',HI,HI']
          have H := Hcoeff (ed e).card (ed f).card (overlap ed e f) (hm e) (hm f) HC.2
            (gainStaticRankReserve (ed e).card (ed f).card+rankCredit (ed e).card)
            (by rw [← gainStaticRankReserve_symm (ed e).card (ed f).card,← hsym,HB'.1,Hmix _ HB'.2.1])
          have HQ := mul_le_mul_of_nonneg_right H (mul_nonneg (hw e) (hw f))
          nlinarith only [HR,HQ]
        · have HD : D e f = 0 := if_neg HB
          have HD' : D f e = 0 := if_neg HB'
          have HI : I e f = 0 := if_neg (fun h => HB h.1)
          have HI' : I f e = 0 := if_neg (fun h => HB' h.1)
          rw [HD,HD',HI,HI']
          have HT : gainStaticRankReserve (ed e).card (ed f).card  ≤ 
            (2+rankExcess (ed e).card (ed f).card)*overlap ed e f-2 := by
            have H := Hbase _ _ (hm e) (hm f)
            have hn := rankExcess_nonneg (hm e) (hm f)
            nlinarith only [H,mul_nonneg (show 0 ≤ 2+rankExcess (ed e).card (ed f).card by linarith)
              (sub_nonneg.mpr HC.2)]
          have HQ := mul_le_mul_of_nonneg_right HT (mul_nonneg (hw e) (hw f))
          linarith only [HR,HQ]
    · have HCs : ¬(label f ≠ label e ∧ 1 ≤ overlap ed f e) := by
        rw [overlap_symm_eq]
        exact fun H => HC ⟨Ne.symm H.1,H.2⟩
      have HB : ¬mixedExternalBudget ed label e f := fun h => HC ⟨h.2.2.1,h.2.2.2⟩
      have HB' : ¬mixedExternalBudget ed label f e := fun h => HCs ⟨h.2.2.1,h.2.2.2⟩
      simp [HC,HCs,HB,HB',R,D,I,gainExternalRankReserve,gainExternalRankSpend,gainExternalIntersectionSpend]
  let B (e f : E) := R e f + D e f + I e f
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun e _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun f _ => HP e f))
  change (∑ e,∑ f,(B e f+B f e)) ≤ ∑ e,∑ f,(A e f+A f e) at H
  simp only [Finset.sum_add_distrib] at H
  rw [Finset.sum_comm (f := fun e f => B f e),Finset.sum_comm (f := fun e f => A f e)] at H
  change (∑ e,∑ f,B e f) ≤ ∑ e,∑ f,A e f
  linarith only [H]

#print axioms gain_external_budget_with_reserve
end
end FKS
