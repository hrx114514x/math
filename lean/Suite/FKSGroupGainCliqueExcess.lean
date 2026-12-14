import Suite.FKSRetainBudgetSubtype
import Suite.FKSGroupGainClipExternal

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainCliquePair (ed : E→Finset V) (x : E→ℝ) (e f : E) : ℝ :=
  ((meetingTerm ed x e f-overlapTerm ed x e f)+
    (meetingTerm ed x f e-overlapTerm ed x f e))/2

def gainCliqueLinear (ed : E→Finset V) (x : E→ℝ) (e : E) : ℝ :=
  (((ed e).card:ℝ)*discount (ed e).card-1)*edgeMass ed x e

theorem gainCliquePair_nonpos (ed : E→Finset V) (x : E→ℝ) (hx : ∀ e,0≤x e)
    (hne : ∀ e,(ed e).Nonempty) (e f : E) (h : (ed e∩ed f).Nonempty) :
    gainCliquePair ed x e f≤0 := by
  have Hdisc (e : E) : 0<discount (ed e).card := div_pos one_pos (rankFactor_pos (hne e).card_pos)
  have hα : 0≤edgeMass ed x e*edgeMass ed x f :=
    mul_nonneg (mul_nonneg (Hdisc e).le (hx e)) (mul_nonneg (Hdisc f).le (hx f))
  have hswap : (ed f∩ed e).Nonempty := by rwa [Finset.inter_comm]
  have hM : 1≤overlap ed e f := by
    unfold overlap
    exact_mod_cast h.card_pos
  have HM : overlap ed f e=overlap ed e f := by simp [overlap,Finset.inter_comm]
  have hR : 2≤discount (ed e).card/discount (ed f).card+discount (ed f).card/discount (ed e).card := by
    let a := discount (ed e).card
    let b := discount (ed f).card
    have Hap : 0<a := Hdisc e
    have Hbp : 0<b := Hdisc f
    change (2:ℝ)≤a/b+b/a
    rw [div_add_div _ _ Hbp.ne' Hap.ne']
    exact (le_div_iff₀ (mul_pos Hbp Hap)).mpr (by nlinarith only [sq_nonneg (a-b)])
  have hM2 : 2≤(discount (ed e).card/discount (ed f).card+discount (ed f).card/discount (ed e).card)*overlap ed e f := by
    have H := mul_le_mul hR hM zero_le_one (by linarith only [hR])
    simpa using H
  have Hov (a b : E) : overlapTerm ed x a b =
      (discount (ed a).card/discount (ed b).card)*(overlap ed a b*(edgeMass ed x a*edgeMass ed x b)) := by
    unfold overlapTerm edgeMass
    field_simp [(Hdisc b).ne']
    <;> ring
  have Hpair : gainCliquePair ed x e f=
      (2-(discount (ed e).card/discount (ed f).card+discount (ed f).card/discount (ed e).card)*overlap ed e f)*
        (edgeMass ed x e*edgeMass ed x f)/2 := by
    simp only [gainCliquePair,meetingTerm,if_pos h,if_pos hswap,Hov,HM]
    ring
  rw [Hpair]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hM2) hα)
    (by norm_num)

theorem cliqueCost_symmetrize (ed : E→Finset V) (x : E→ℝ) :
    cliqueCost ed x=(∑ e,gainCliqueLinear ed x e)+∑ e,∑ f,gainCliquePair ed x e f := by
  classical
  unfold cliqueCost internalCost gainCliquePair gainCliqueLinear
  simp only [if_true,← Finset.sum_div,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm (f := fun e f => meetingTerm ed x f e-overlapTerm ed x f e)]
  ring

/-- After removing all rank-two labels, the ordinary clique inequality
charges at most (2/3) times their total clipped mass. -/
theorem gain_clipped_clique_excess_le_two_mass (ed : E→Finset V) (x : E→ℝ)
    (hx : Feasible ed x) (hr : ∀ e,2≤(ed e).card)
    (Hcl : ∀ e f,(ed e∩ed f).Nonempty) :
    cliqueCost ed x-(1-(∑ e,edgeMass ed x e))/3≤
      (2/3)*(∑ e∈Finset.univ.filter (fun e => (ed e).card=2),edgeMass ed x e) := by
  classical
  let high (e : E) := 3≤(ed e).card
  let x' (e : E) := if high e then x e else 0
  let W := ∑ e∈Finset.univ.filter (fun e => (ed e).card=2),edgeMass ed x e
  have Hr (e : E) : ¬high e↔(ed e).card=2 := by have H := hr e; unfold high; omega
  have hMass : (∑ e,edgeMass ed x e)=(∑ e,edgeMass ed x' e)+W := by
    unfold W
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : high e
    · have HH : (ed e).card≠2 := fun h => (Hr e).mpr h H
      simp [edgeMass,x',H,HH]
    · simp [edgeMass,x',H,(Hr e).mp H]
  have hLin : (∑ e,gainCliqueLinear ed x e)=
      (∑ e,gainCliqueLinear ed x' e)+(1/3)*W := by
    unfold W
    rw [Finset.mul_sum]
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : high e
    · have HH : (ed e).card≠2 := fun h => (Hr e).mpr h H
      simp [gainCliqueLinear,edgeMass,x',H,HH]
    · have HH := (Hr e).mp H
      norm_num [gainCliqueLinear,edgeMass,x',H,HH,discount,rankFactor]
  have hPair : (∑ e,∑ f,gainCliquePair ed x e f)≤∑ e,∑ f,gainCliquePair ed x' e f := by
    apply Finset.sum_le_sum
    intro e _
    apply Finset.sum_le_sum
    intro f _
    by_cases HE : high e <;> by_cases HF : high f
    · simp [gainCliquePair,meetingTerm,overlapTerm,edgeMass,x',HE,HF]
    · have HZ : gainCliquePair ed x' e f=0 := by simp [gainCliquePair,meetingTerm,overlapTerm,edgeMass,x',HF,Hcl]
      rw [HZ]
      exact gainCliquePair_nonpos ed x hx.1 (fun a => (Hcl a a).mono (Finset.inter_subset_left)) e f (Hcl e f)
    · have HZ : gainCliquePair ed x' e f=0 := by simp [gainCliquePair,meetingTerm,overlapTerm,edgeMass,x',HE,Hcl]
      rw [HZ]
      exact gainCliquePair_nonpos ed x hx.1 (fun a => (Hcl a a).mono (Finset.inter_subset_left)) e f (Hcl e f)
    · have HZ : gainCliquePair ed x' e f=0 := by simp [gainCliquePair,meetingTerm,overlapTerm,edgeMass,x',HE,Hcl]
      rw [HZ]
      exact gainCliquePair_nonpos ed x hx.1 (fun a => (Hcl a a).mono (Finset.inter_subset_left)) e f (Hcl e f)
  let label (e : E) : Bool := decide (high e)
  have Hfeas := feasible_label_subtype ed x label true hx
  have Hsize (e : {e // label e=true}) : 3≤(ed e.1).card := by simpa [label] using e.2
  have HH := high_clique_cost (fun e : {e // label e=true} => ed e.1) (fun e => x e.1)
    Hfeas Hsize (fun e f => Hcl e.1 f.1)
  rw [ordered_cost_label_subtype,clique_mass_label_subtype] at HH
  have HCost : orderedPartCost ed x label true=cliqueCost ed x' := by
    unfold orderedPartCost linearSurcharge cliqueCost internalCost
    simp only [if_true]
    congr 1
    · apply Finset.sum_congr rfl
      intro e _
      by_cases HE : high e <;> simp [label,x',edgeMass,HE]
    · apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      by_cases HE : high e <;> by_cases HF : high f <;>
        simp [label,x',meetingTerm,overlapTerm,edgeMass,HE,HF,Hcl]
  have HMass : cliqueMass label (edgeMass ed x) true=∑ e,edgeMass ed x' e := by
    unfold cliqueMass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : high e <;> simp [label,x',edgeMass,H]
  rw [HCost,HMass] at HH
  rw [cliqueCost_symmetrize] at HH ⊢
  rw [hLin,hMass]
  change _≤(2/3)*W
  linarith only [HH,hPair]

#print axioms gain_clipped_clique_excess_le_two_mass
end
end FKS
