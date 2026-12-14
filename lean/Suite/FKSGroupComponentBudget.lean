import Suite.FKSGroupComponentOrdinary
import Suite.FKSRetainBudgetThreeSide

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {edges : E → Finset V} {h : E → ℝ} {s t a b : Finset E}

/-- Residual paid by a covering side to pivots on the opposite side.
The hypotheses are exactly the uniform §8 cover-list bounds, not the
conclusion about a whole component. -/
structure SideResidualProfile (edges : E → Finset V) (side other : Finset E) (rho : ℝ) : Prop where
  nonneg : 0 ≤ rho
  pivot_bound : rho ≤ (other.card:ℝ)/3
  fee_bound : rho ≤ ∑ e ∈ side, componentSideFee (edges e).card
  one_bound : side.card = 1 → rho = 0
  two_bound : side.card = 2 → rho ≤ 1/24
  three_bound : side.card = 3 → rho ≤ 1/5
  three_deficit : side.card = 3 → -1/400 ≤ (∑ e ∈ side, rankPenalty (edges e).card)-rho

def componentActualExpectedCost (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (a b : Finset E) (rhoA rhoB : ℝ) : ℝ :=
  (∑ e ∈ a,ordinaryChoiceMean R e)+(∑ e ∈ b,ordinaryChoiceMean L e)+rhoA+rhoB

theorem componentActualExpectedCost_swap (L : BlockerAssignment edges h s)
    (R : BlockerAssignment edges h t) (a b : Finset E) (rhoA rhoB : ℝ) :
    componentActualExpectedCost L R a b rhoA rhoB =
      componentActualExpectedCost R L b a rhoB rhoA := by
  unfold componentActualExpectedCost
  ring

theorem side_ordinary_plus_three_residual
    (A : BlockerAssignment edges h s) (P : SideResidualProfile edges a b rho)
    (h3 : a.card = 3) (hrank : ∀ e, 2 ≤ (edges e).card) :
    (∑ e ∈ a,ordinaryChoiceMean A e)+rho ≤ 2+1/400 := by
  have H := ordinary_sum_le_rank_base edges h s a A hrank
  have Hρ := P.three_deficit h3
  have hSum :
      (∑ e ∈ a, (1/3+starSurcharge ((edges e).card:ℝ))) =
      2 - ∑ e ∈ a,rankPenalty (edges e).card := by
    have Hcs : (∑ _e ∈ a,(2:ℝ)/3) = 2 := by simp [h3,nsmul_eq_mul]; norm_num
    calc
      _ = ∑ e ∈ a, ((2:ℝ)/3 - rankPenalty (edges e).card) := by
        apply Finset.sum_congr rfl
        intro e _
        unfold rankPenalty
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,Hcs]
  rw [hSum] at H
  linarith only [H,Hρ]

/-- Cyclic components use at most one unit per vertex; large tree
components use at most 5/7 per vertex, so they also pay the two-unit
tree reduction. This is on the actual two-sided component cost. -/
theorem component_actual_large_or_cycle
    (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (PA : SideResidualProfile edges a b rhoA) (PB : SideResidualProfile edges b a rhoB)
    (hrank : ∀ e, 2 ≤ (edges e).card)
    (hcase : a.card + b.card ≤ (componentLinks edges a b).card ∨
      (7 ≤ a.card+b.card ∧ a.card+b.card = (componentLinks edges a b).card+1)) :
    componentActualExpectedCost L R a b rhoA rhoB ≤
      2*((componentLinks edges a b).card:ℝ) - ((a.card:ℝ)+(b.card:ℝ)) := by
  unfold componentActualExpectedCost
  rcases hcase with hc | ⟨hbig,htree⟩
  · have H : (a.card:ℝ)+(b.card:ℝ) ≤ (componentLinks edges a b).card := by exact_mod_cast hc
    have Ha := ordinary_sum_le_two_thirds edges h t a R hrank
    have Hb := ordinary_sum_le_two_thirds edges h s b L hrank
    linarith only [H,Ha,Hb,PA.pivot_bound,PB.pivot_bound]
  · have Hbig : (7:ℝ) ≤ (a.card:ℝ)+(b.card:ℝ) := by exact_mod_cast hbig
    have Htree : (a.card:ℝ)+(b.card:ℝ) = ((componentLinks edges a b).card:ℝ)+1 := by exact_mod_cast htree
    have side (p : Finset E) :
        (∑ e ∈ p, (1/3+starSurcharge ((edges e).card:ℝ))) +
          (∑ e ∈ p, componentSideFee (edges e).card) ≤ (5/7)*(p.card:ℝ) := by
      rw [← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _e ∈ p,(5:ℝ)/7 := Finset.sum_le_sum
          (fun e _ => component_rank_fee_bound _ (hrank e))
        _ = _ := by simp [nsmul_eq_mul]; ring
    have Ha := ordinary_sum_le_rank_base edges h t a R hrank
    have Hb := ordinary_sum_le_rank_base edges h s b L hrank
    linarith only [Hbig,Htree,Ha,Hb,side a,side b,PA.fee_bound,PB.fee_bound]

theorem component_actual_small_star
    (F : ComponentFace edges h s t a b)
    (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (PA : SideResidualProfile edges a b rhoA) (PB : SideResidualProfile edges b a rhoB)
    (hh : ∀ e, 0 < h e) (hrank : ∀ e, 2 ≤ (edges e).card)
    (ha : a.card = 1) (hb : 1 ≤ b.card) (hsmall : a.card+b.card ≤ 5)
    (htree : a.card+b.card = (componentLinks edges a b).card+1)
    (hno : (∀ e ∈ b, h (L.pivot e) < 2*loss edges s h e) → rhoB = 0) :
    componentActualExpectedCost L R a b rhoA rhoB ≤
      2*((componentLinks edges a b).card:ℝ) - ((a.card:ℝ)+(b.card:ℝ)) := by
  classical
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp ha
  have HW := F.center_strict R hf hh
  have Ha : (∑ e ∈ a, ordinaryChoiceMean R e) = 0 := by
    rw [hf,Finset.sum_singleton,HW]
  have Htree : (a.card:ℝ)+(b.card:ℝ) = ((componentLinks edges a b).card:ℝ)+1 := by exact_mod_cast htree
  have hbOrd := ordinary_sum_le_two_thirds edges h s b L hrank
  rw [componentActualExpectedCost,Ha, PA.one_bound ha]
  simp only [ha,Nat.cast_one] at Htree ⊢
  have hb4 : b.card ≤ 4 := by omega
  have htr : b.card+a.card = (componentLinks edges b a).card+1 := by
    rw [componentLinks_card_swap edges b a,Nat.add_comm]
    exact htree
  interval_cases hkb : b.card
  · obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hkb
    have hG : (∑ e ∈ b,ordinaryChoiceMean L e) = 0 := by
      rw [hg,Finset.sum_singleton,F.symm.center_strict L hg hh]
    have hr := PB.one_bound hkb
    norm_num [hkb] at Htree ⊢
    linarith only [Htree,hG,hr]
  · have hB := F.symm.two_side_ordinary L hkb (by simpa [hkb] using htr) hrank
    have hr := PB.two_bound hkb
    norm_num [hkb] at Htree ⊢
    linarith only [Htree,hB,hr]
  · norm_num [hkb] at Htree hbOrd ⊢
    by_cases hr : ∀ e ∈ b, h (L.pivot e) < 2*loss edges s h e
    · have hz := hno hr
      linarith only [Htree,hbOrd,hz]
    · push_neg at hr
      obtain ⟨e,he,hew⟩ := hr
      have HH := ordinary_side_one_weak_saving edges h s b L hrank e he hew
      norm_num [hkb] at HH
      have hB := PB.three_bound hkb
      linarith only [Htree,HH,hB]
  · have hB := PB.pivot_bound
    norm_num [hkb,ha] at Htree hbOrd hB ⊢
    linarith only [Htree,hbOrd,hB]

/-- Every actual tree with at most five vertices. Only the side residual
estimates and the activation-zero implication appear as hypotheses. -/
theorem component_actual_small_tree
    (F : ComponentFace edges h s t a b)
    (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (PA : SideResidualProfile edges a b rhoA) (PB : SideResidualProfile edges b a rhoB)
    (hh : ∀ e, 0 < h e) (hrank : ∀ e, 2 ≤ (edges e).card)
    (ha : 1 ≤ a.card) (hb : 1 ≤ b.card) (hsmall : a.card+b.card ≤ 5)
    (htree : a.card+b.card = (componentLinks edges a b).card+1)
    (hnoA : b.card=1 → (∀ e ∈ a, h (R.pivot e) < 2*loss edges t h e) → rhoA = 0)
    (hnoB : a.card=1 → (∀ e ∈ b, h (L.pivot e) < 2*loss edges s h e) → rhoB = 0) :
    componentActualExpectedCost L R a b rhoA rhoB ≤
      2*((componentLinks edges a b).card:ℝ) - ((a.card:ℝ)+(b.card:ℝ)) := by
  classical
  have hswap : b.card+a.card = (componentLinks edges b a).card+1 := by
    rw [componentLinks_card_swap edges b a,Nat.add_comm]
    exact htree
  by_cases hA : a.card=1
  · exact component_actual_small_star F L R PA PB hh hrank hA hb hsmall htree (hnoB hA)
  by_cases hB : b.card=1
  · rw [componentActualExpectedCost_swap,componentLinks_card_swap edges a b,add_comm (a.card:ℝ)]
    exact component_actual_small_star F.symm R L PB PA hh hrank hB ha (by omega) hswap (hnoA hB)
  have Htree : (a.card:ℝ)+(b.card:ℝ) = ((componentLinks edges a b).card:ℝ)+1 := by exact_mod_cast htree
  unfold componentActualExpectedCost
  have hcases : (a.card=2 ∧ b.card=2) ∨ (a.card=2 ∧ b.card=3) ∨ (a.card=3 ∧ b.card=2) := by omega
  rcases hcases with ⟨hA,hB⟩|⟨hA,hB⟩|⟨hA,hB⟩
  · have HA := F.two_side_ordinary R hA htree hrank
    have HB := F.symm.two_side_ordinary L hB hswap hrank
    have HρA := PA.two_bound hA
    have HρB := PB.two_bound hB
    norm_num [hA,hB] at Htree ⊢
    linarith only [Htree,HA,HB,HρA,HρB]
  · have HA := F.two_side_ordinary R hA htree hrank
    have HB := side_ordinary_plus_three_residual L PB hB hrank
    have HρA := PA.two_bound hA
    norm_num [hA,hB] at Htree ⊢
    linarith only [Htree,HA,HB,HρA]
  · have HA := side_ordinary_plus_three_residual R PA hA hrank
    have HB := F.symm.two_side_ordinary L hB hswap hrank
    have HρB := PB.two_bound hB
    norm_num [hA,hB] at Htree ⊢
    linarith only [Htree,HA,HB,HρB]

#print axioms side_ordinary_plus_three_residual
#print axioms component_actual_large_or_cycle
#print axioms component_actual_small_tree
end
end FKS
