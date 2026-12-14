import Suite.FKSGroupComponentBudget
import Suite.FKSGroupComponentTagged

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {edges : E → Finset V} {h : E → ℝ} {s t a b : Finset E}

def componentTagRank (edges : E → Finset V) : E ⊕ E → ℕ :=
  Sum.elim (fun e => (edges e).card) (fun e => (edges e).card)

def componentTagOrdinary (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t) :
    E ⊕ E → ℝ :=
  Sum.elim (ordinaryChoiceMean R) (ordinaryChoiceMean L)

theorem componentTagOrdinary_le (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (hrank : ∀ e, 2 ≤ (edges e).card) (v : E ⊕ E) :
    componentTagOrdinary L R v ≤ componentBase (componentTagRank edges v) := by
  cases v with
  | inl e => exact ordinary_means_le_full R e (hrank e)
  | inr e => exact ordinary_means_le_full L e (hrank e)

theorem componentTagRank_ge (hrank : ∀ e, 2 ≤ (edges e).card) (v : E ⊕ E) :
    2 ≤ componentTagRank edges v := by cases v <;> apply hrank

theorem componentTagFee_bound (PA : SideResidualProfile edges a b rhoA)
    (PB : SideResidualProfile edges b a rhoB) :
    rhoA+rhoB ≤ ∑ v ∈ componentLabels a b, componentSideFee (componentTagRank edges v) := by
  rw [componentLabels_sum]
  simp only [componentTagRank,Sum.elim_inl,Sum.elim_inr]
  exact add_le_add PA.fee_bound PB.fee_bound

theorem componentLabel_cost_eq (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (a b : Finset E) (rhoA rhoB : ℝ) :
    componentActualExpectedCost L R a b rhoA rhoB =
      (∑ v ∈ componentLabels a b, componentTagOrdinary L R v)+(rhoA+rhoB) := by
  rw [componentLabels_sum]
  simp only [componentTagOrdinary,Sum.elim_inl,Sum.elim_inr]
  unfold componentActualExpectedCost
  ring

theorem component_six_one_zero
    (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (PA : SideResidualProfile edges a b rhoA) (PB : SideResidualProfile edges b a rhoB)
    (hrank : ∀ e, 2 ≤ (edges e).card) (h6 : a.card+b.card=6)
    (v : E ⊕ E) (hv : v ∈ componentLabels a b) (hz : componentTagOrdinary L R v ≤ 0) :
    componentActualExpectedCost L R a b rhoA rhoB ≤ 4 := by
  rw [componentLabel_cost_eq]
  exact six_vertices_one_strict (componentLabels a b) (componentTagRank edges)
    (componentTagOrdinary L R) (rhoA+rhoB) (by rw [componentLabels_card,h6])
    (fun v _ => componentTagRank_ge hrank v) (fun v _ => componentTagOrdinary_le L R hrank v)
    (componentTagFee_bound PA PB) v hv hz

theorem component_six_two_tied_side (F : ComponentFace edges h s t a b)
    (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (PA : SideResidualProfile edges a b rhoA) (PB : SideResidualProfile edges b a rhoB)
    (hrank : ∀ e, 2 ≤ (edges e).card) (h6 : a.card+b.card=6)
    (h2 : a.card=2)
    (htree : a.card+b.card=(componentLinks edges a b).card+1)
    (hnstrict : ∀ e ∈ a, h (R.pivot e) ≤ 2*loss edges t h e) :
    componentActualExpectedCost L R a b rhoA rhoB ≤ 4 := by
  obtain ⟨e,f,hef,ha⟩ := Finset.card_eq_two.mp h2
  have he : e ∈ a := by simp [ha]
  have hf : f ∈ a := by simp [ha]
  have H := F.two_side_both_tied R h2 htree hnstrict
  rw [componentLabel_cost_eq]
  refine six_vertices_two_ties (componentLabels a b) (componentTagRank edges)
    (componentTagOrdinary L R) (rhoA+rhoB) (by rw [componentLabels_card,h6])
    (fun v _ => componentTagRank_ge hrank v) (fun v _ => componentTagOrdinary_le L R hrank v)
    (componentTagFee_bound PA PB) (Sum.inl e) (Sum.inl f)
    ((mem_componentLabels_left a b e).mpr he) ((mem_componentLabels_left a b f).mpr hf) (fun H => hef (Sum.inl.inj H)) ?_
  intro v hv
  have H' : v = Sum.inl e ∨ v = Sum.inl f := by simpa using hv
  rcases H' with rfl | rfl
  · change ordinaryChoiceMean R e ≤ componentBase (edges e).card * (((edges e).card:ℝ)/(((edges e).card:ℝ)+1))
    rw [← mul_div_assoc]
    exact ordinary_mean_tied_rank_bound R e (hrank e) (H e he)
  · change ordinaryChoiceMean R f ≤ componentBase (edges f).card * (((edges f).card:ℝ)/(((edges f).card:ℝ)+1))
    rw [← mul_div_assoc]
    exact ordinary_mean_tied_rank_bound R f (hrank f) (H f hf)

def sidePenaltyDeficit (edges : E → Finset V) (side : Finset E) (rho : ℝ) : ℝ :=
  (∑ e ∈ side,rankPenalty (edges e).card)-rho

/-- The additional information needed only in the exceptional 3×3 case:
either the cover-list deficits already balance, or a concrete low-rank
nonrejected vertex supplies the needed five-thousandths saving. -/
def ThreeSideCertificate (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (a b : Finset E) (rhoA rhoB : ℝ) : Prop :=
  (0 ≤ sidePenaltyDeficit edges a rhoA ∧ 0 ≤ sidePenaltyDeficit edges b rhoB) ∨
  (1/400 ≤ sidePenaltyDeficit edges a rhoA ∨ 1/400 ≤ sidePenaltyDeficit edges b rhoB) ∨
  (∃ e ∈ a, (edges e).card ≤ 3 ∧ 2*loss edges t h e ≤ h (R.pivot e)) ∨
  (∃ e ∈ b, (edges e).card ≤ 3 ∧ 2*loss edges s h e ≤ h (L.pivot e))

theorem side_base_sum_three (edges : E → Finset V) (side : Finset E) (h3 : side.card = 3) :
    (∑ e ∈ side,componentBase (edges e).card) = 2-∑ e ∈ side,rankPenalty (edges e).card := by
  have Hcs : (∑ _e ∈ side,(2:ℝ)/3) = 2 := by simp [h3,nsmul_eq_mul]; norm_num
  calc
    _ = ∑ e ∈ side, ((2:ℝ)/3-rankPenalty (edges e).card) := by
      apply Finset.sum_congr rfl
      intro e _
      unfold componentBase rankPenalty
      ring
    _ = _ := by rw [Finset.sum_sub_distrib,Hcs]

theorem component_three_side_balance (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (PA : SideResidualProfile edges a b rhoA) (PB : SideResidualProfile edges b a rhoB)
    (hrank : ∀ e, 2 ≤ (edges e).card) (h3A : a.card=3) (h3B : b.card=3)
    (HC : ThreeSideCertificate L R a b rhoA rhoB) :
    componentActualExpectedCost L R a b rhoA rhoB ≤ 4 := by
  let sa := (∑ e ∈ a,componentBase (edges e).card) - ∑ e ∈ a,ordinaryChoiceMean R e
  let sb := (∑ e ∈ b,componentBase (edges e).card) - ∑ e ∈ b,ordinaryChoiceMean L e
  have hsa : 0 ≤ sa := sub_nonneg.mpr (ordinary_sum_le_rank_base edges h t a R hrank)
  have hsb : 0 ≤ sb := sub_nonneg.mpr (ordinary_sum_le_rank_base edges h s b L hrank)
  have H : 0 ≤ sidePenaltyDeficit edges a rhoA+sidePenaltyDeficit edges b rhoB+(sa+sb) := by
    apply six_vertices_three_side_account _ _ _ (PA.three_deficit h3A) (PB.three_deficit h3B)
      (add_nonneg hsa hsb)
    rcases HC with H | H | ⟨e,he,hr,hweak⟩ | ⟨e,he,hr,hweak⟩
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr H)
    · have HH : 1/200 ≤ sa := ordinary_side_weak_total_saving R a hrank e he hr hweak
      exact Or.inl (by simpa only [add_zero] using add_le_add HH hsb)
    · have HH : 1/200 ≤ sb := ordinary_side_weak_total_saving L b hrank e he hr hweak
      exact Or.inl (by simpa only [zero_add] using add_le_add hsa HH)
  dsimp only [sa,sb,sidePenaltyDeficit] at H
  rw [side_base_sum_three edges a h3A,side_base_sum_three edges b h3B] at H
  unfold componentActualExpectedCost
  linarith only [H]

/-- All six-vertex cases on an actual component interface. The only
extra case information is the explicit 3×3 certificate. -/
theorem component_actual_six (F : ComponentFace edges h s t a b)
    (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (PA : SideResidualProfile edges a b rhoA) (PB : SideResidualProfile edges b a rhoB)
    (hh : ∀ e, 0 < h e) (hrank : ∀ e, 2 ≤ (edges e).card)
    (ha : 1 ≤ a.card) (hb : 1 ≤ b.card) (h6 : a.card+b.card=6)
    (htree : a.card+b.card=(componentLinks edges a b).card+1)
    (h3 : a.card=3 → b.card=3 → ThreeSideCertificate L R a b rhoA rhoB) :
    componentActualExpectedCost L R a b rhoA rhoB ≤ 4 := by
  classical
  by_cases hAstr : ∃ e ∈ a, 2*loss edges t h e < h (R.pivot e)
  · obtain ⟨e,he,H⟩ := hAstr
    exact component_six_one_zero L R PA PB hrank h6 (.inl e)
      ((mem_componentLabels_left a b e).mpr he) (ordinary_means_strict R e H).le
  by_cases hBstr : ∃ e ∈ b, 2*loss edges s h e < h (L.pivot e)
  · obtain ⟨e,he,H⟩ := hBstr
    exact component_six_one_zero L R PA PB hrank h6 (.inr e)
      ((mem_componentLabels_right a b e).mpr he) (ordinary_means_strict L e H).le
  by_cases ha1 : a.card=1
  · obtain ⟨e,He⟩ := Finset.card_eq_one.mp ha1
    exact component_six_one_zero L R PA PB hrank h6 (.inl e)
      ((mem_componentLabels_left a b e).mpr (by simp [He])) (F.center_strict R He hh).le
  by_cases hb1 : b.card=1
  · obtain ⟨e,He⟩ := Finset.card_eq_one.mp hb1
    exact component_six_one_zero L R PA PB hrank h6 (.inr e)
      ((mem_componentLabels_right a b e).mpr (by simp [He])) (F.symm.center_strict L He hh).le
  by_cases ha2 : a.card=2
  · exact component_six_two_tied_side F L R PA PB hrank h6 ha2 htree
      (fun e he => le_of_not_gt (fun H => hAstr ⟨e,he,H⟩))
  by_cases hb2 : b.card=2
  · rw [componentActualExpectedCost_swap]
    have hswap : b.card+a.card=(componentLinks edges b a).card+1 := by
      rw [componentLinks_card_swap edges b a,Nat.add_comm]
      exact htree
    exact component_six_two_tied_side F.symm R L PB PA hrank (by omega) hb2 hswap
      (fun e he => le_of_not_gt (fun H => hBstr ⟨e,he,H⟩))
  have HA : a.card=3 := by omega
  have HB : b.card=3 := by omega
  exact component_three_side_balance L R PA PB hrank HA HB (h3 HA HB)

#print axioms component_six_two_tied_side
#print axioms component_three_side_balance
#print axioms component_actual_six
end
end FKS
