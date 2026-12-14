import Suite.FKSStarCost
import Suite.FKSStarProbability

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C]

/-- An oriented budget for mixed-rank pairs: a pair is indexed solely by
(two-edge, larger edge), so the two terms of its symmetric external budget
can be spent separately, but neither can be spent twice. -/
def mixedExternalBudget (ed : E → Finset V) (label : E → C) (e f : E) : Prop :=
  (ed e).card = 2 ∧ 3 ≤ (ed f).card ∧ label e ≠ label f ∧ 1 ≤ overlap ed e f

def externalOriented (ed : E → Finset V) (x : E → ℝ) (label : E → C) (e f : E) : ℝ :=
  if label e = label f then 0 else overlapTerm ed x e f - meetingTerm ed x e f

theorem overlap_symm_eq (ed : E → Finset V) (e f : E) :
    overlap ed f e = overlap ed e f := by simp [overlap, Finset.inter_comm]

theorem external_pair_formula (ed : E → Finset V) (x : E → ℝ) (label : E → C)
    (hmin : ∀ e, 1 ≤ (ed e).card) (e f : E) :
    externalOriented ed x label e f + externalOriented ed x label f e =
    if label e ≠ label f ∧ 1 ≤ overlap ed e f then
      ((2 + rankExcess (ed e).card (ed f).card) * overlap ed e f - 2) *
        (edgeMass ed x e * edgeMass ed x f) else 0 := by
  have hd (c : E) : discount (ed c).card ≠ 0 :=
    (div_pos one_pos (rankFactor_pos (hmin c))).ne'
  have hw (a b : E) : overlapTerm ed x a b =
      (discount (ed a).card / discount (ed b).card) *
        (overlap ed a b * (edgeMass ed x a * edgeMass ed x b)) := by
    unfold overlapTerm edgeMass
    field_simp [hd b]
    <;> ring
  by_cases hc : label e = label f
  · rw [externalOriented, externalOriented, if_pos hc, if_pos hc.symm]
    have HT : ¬ (label e ≠ label f ∧ 1 ≤ overlap ed e f) := fun H => H.1 hc
    rw [if_neg HT, zero_add]
  have hc' : label f ≠ label e := Ne.symm hc
  have hcard : 1 ≤ overlap ed e f ↔ (ed e ∩ ed f).Nonempty := by
    unfold overlap
    exact_mod_cast (show 1 ≤ (ed e ∩ ed f).card ↔ (ed e ∩ ed f).Nonempty from
      Finset.card_pos)
  by_cases hn : (ed e ∩ ed f).Nonempty
  · have hn' : (ed f ∩ ed e).Nonempty := by simpa [Finset.inter_comm] using hn
    have H : label e ≠ label f ∧ 1 ≤ overlap ed e f := ⟨hc,hcard.mpr hn⟩
    rw [if_pos H]
    simp only [externalOriented, if_neg hc, if_neg hc', hw, meetingTerm, if_pos hn, if_pos hn',
      overlap_symm_eq ed e f, rankExcess]
    ring
  · have hn' : ¬ (ed f ∩ ed e).Nonempty := by simpa [Finset.inter_comm] using hn
    have hz : overlap ed e f = 0 := by
      simp [overlap, Finset.not_nonempty_iff_eq_empty.mp hn]
    have hz' := (overlap_symm_eq ed e f).trans hz
    have H : ¬ (label e ≠ label f ∧ 1 ≤ overlap ed e f) := fun K => hn (hcard.mp K.2)
    rw [if_neg H]
    simp only [externalOriented,if_neg hc,if_neg hc',hw,meetingTerm,if_neg hn,if_neg hn',hz,hz',
      zero_mul,mul_zero,sub_zero,add_zero]

def spentMixedPair (ed : E → Finset V) (x : E → ℝ) (label : E → C) (e f : E) : ℝ :=
  if mixedExternalBudget ed label e f then
    (rankExcess (ed e).card (ed f).card +
      (if 2 ≤ overlap ed e f then 2 else 0)) * (edgeMass ed x e * edgeMass ed x f)
  else 0

theorem spent_mixed_pairs_le_external (ed : E → Finset V) (x : E → ℝ) (label : E → C)
    (hmin : ∀ e, 1 ≤ (ed e).card) (hx : ∀ e, 0 ≤ x e) :
    (∑ e, ∑ f, spentMixedPair ed x label e f) ≤ externalCost label ed x := by
  let y := edgeMass ed x
  have hy (e : E) : 0 ≤ y e :=
    mul_nonneg (div_nonneg zero_le_one (rankFactor_pos (hmin e)).le) (hx e)
  let A := externalOriented ed x label
  let B := spentMixedPair ed x label
  have exc (e f : E) : rankExcess (ed f).card (ed e).card =
      rankExcess (ed e).card (ed f).card := by unfold rankExcess; ring
  have hpoint (e f : E) : B e f + B f e ≤ A e f + A f e := by
    rw [show A e f + A f e = _ from external_pair_formula ed x label hmin e f]
    have he := rankExcess_nonneg (hmin e) (hmin f)
    have hf := rankExcess_nonneg (hmin f) (hmin e)
    have hcoeff (a o : ℝ) (ha : 0 ≤ a) (ho : 1 ≤ o) :
        a + (if 2 ≤ o then 2 else 0) ≤ (2+a)*o-2 := by
      have hh := mul_nonneg (show 0 ≤ 2+a by linarith) (sub_nonneg.mpr ho)
      by_cases H : 2 ≤ o
      · rw [if_pos H]
        nlinarith only [mul_nonneg (show 0 ≤ 2+a by linarith) (sub_nonneg.mpr H), ha]
      · rw [if_neg H]; linarith only [hh]
    by_cases hb : mixedExternalBudget ed label e f
    · have hb' : ¬ mixedExternalBudget ed label f e := by
        intro H
        unfold mixedExternalBudget at hb H
        omega
      rw [show B e f = _ from if_pos hb, show B f e = 0 from if_neg hb']
      obtain ⟨_,_,hl,ho⟩ := hb
      have H : label e ≠ label f ∧ 1 ≤ overlap ed e f := ⟨hl,ho⟩
      rw [add_zero, if_pos H]
      exact mul_le_mul_of_nonneg_right (hcoeff _ _ he ho) (mul_nonneg (hy e) (hy f))
    · by_cases hb' : mixedExternalBudget ed label f e
      · rw [show B e f = 0 from if_neg hb, show B f e = _ from if_pos hb', zero_add]
        obtain ⟨_,_,hl,ho⟩ := hb'
        rw [overlap_symm_eq ed e f, exc e f, mul_comm (edgeMass ed x f) (edgeMass ed x e)]
        rw [overlap_symm_eq ed e f] at ho
        have H : label e ≠ label f ∧ 1 ≤ overlap ed e f := ⟨Ne.symm hl,ho⟩
        rw [if_pos H]
        exact mul_le_mul_of_nonneg_right (hcoeff _ _ he ho) (mul_nonneg (hy e) (hy f))
      · rw [show B e f = 0 from if_neg hb, show B f e = 0 from if_neg hb', zero_add]
        split
        · rename_i hp
          exact mul_nonneg (by
            have H := mul_nonneg (show 0 ≤ 2 + rankExcess (ed e).card (ed f).card by linarith)
              (sub_nonneg.mpr hp.2)
            linarith only [H,he]) (mul_nonneg (hy e) (hy f))
        · exact le_rfl
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun e _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun f _ => hpoint e f))
  simp only [Finset.sum_add_distrib] at H
  have sw (F : E → E → ℝ) : (∑ e, ∑ f, F f e) = ∑ e, ∑ f, F e f := Finset.sum_comm
  rw [sw B, sw A] at H
  change (∑ e, ∑ f, B e f) ≤ ∑ e, ∑ f, A e f
  linarith only [H]

#print axioms external_pair_formula
#print axioms spent_mixed_pairs_le_external
end
end FKS
