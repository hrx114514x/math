import Suite.FKSGroupGainReservedStarCases
import Suite.FKSRetainBudgetStarResidual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E → Finset V}

theorem gain_grouped_four_leaf_loss (edges : E → Finset V) (x : E → ℝ) (c : V)
    (two large avoid : Finset E) (leaf : E → V) (rank : E → ℕ) (doubleCover : Bool)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hpart : two ∪ large ∪ avoid = Finset.univ)
    (h₂ : ∀ e ∈ two, (edges e).card = 2 ∧ ({c,leaf e} : Finset V) = edges e)
    (h₃ : ∀ e ∈ large, 3 ≤ (edges e).card ∧ c ∈ edges e)
    (ha : ∀ e ∈ avoid, 3 ≤ (edges e).card ∧ c ∉ edges e)
    (hinj : Set.InjOn leaf (two : Set E)) (ht : two.card = 4)
    (hrank : ∀ e ∈ two, 2 ≤ rank e) :
    let y := edgeMass edges x
    let w := ∑ e ∈ avoid, y e
    let D := ∑ e ∈ two, rankCredit (rank e)*y e
    let DD := if doubleCover then 2*w else 0
    let G := gainReservedCliqueCost edges x-(1-(∑ e, y e))/3
    G ≤ (1/3-w)*(D+DD+fourChoice two rank doubleCover) := by
  classical
  dsimp only
  let y := edgeMass edges x
  let u := ∑ e ∈ two, y e
  let w := ∑ e ∈ avoid, y e
  let G := gainReservedCliqueCost edges x-(1-(∑ e, y e))/3
  let D := ∑ e ∈ two, rankCredit (rank e)*y e
  let Q := ∑ e ∈ two, (y e)^2
  have hy (e : E) : 0 ≤ y e := by
    have hn : 1 ≤ (edges e).card := Finset.card_pos.mpr (by
      obtain ⟨p,hp⟩ := hcl e e
      exact ⟨p,(Finset.mem_inter.mp hp).1⟩)
    exact mul_nonneg (star_discount_nonneg hn) (hx.1 e)
  obtain ⟨hu,hu',hw,hw',hG⟩ :=
    gain_mixed_star_four_envelope edges x c two large avoid leaf hx hcl hpart h₂ h₃ ha hinj ht
  change G ≤ LeanSuite.FKSFourLeaf.envelope u w-Q at hG
  change 0 ≤ u at hu
  change u ≤ 2/3 at hu'
  change 0 ≤ w at hw
  change w < 1/3 at hw'
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun e he =>
    mul_nonneg (rankCredit_nonneg ((by decide : 1 ≤ 2).trans (hrank e he))) (hy e))
  have hQ : u^2/4 ≤ Q := by
    have H := star_leaf_square_average two y (Finset.card_pos.mp (by omega))
    simpa [ht] using H
  have hG' : G ≤ LeanSuite.FKSFourLeaf.envelope u w-u^2/4 := hG.trans (sub_le_sub_left hQ _)
  change G ≤ (1/3-w)*(D + (if doubleCover then 2*w else 0) + fourChoice two rank doubleCover)
  cases doubleCover with
  | true =>
    have h0 : fourChoice two rank true = 0 := by simp [fourChoice]
    simp only [if_true,h0,add_zero]
    have H := star_residual_four_double_cover u w G hu hu' hw hw'.le hG'
    exact H.trans (mul_le_mul_of_nonneg_left (by linarith only [hD0]) (sub_nonneg.mpr hw'.le))
  | false =>
    have hM : 0 ≤ 1/3-w := sub_nonneg.mpr hw'.le
    by_cases hhigh : ∀ e ∈ two, 4 ≤ rank e
    · have Hrank (e : E) (he : e ∈ two) : (3:ℝ)/5 ≤ rankCredit (rank e) := by
        apply le_min (by norm_num)
        have H := rankExcess_two_mono (by decide : 2 ≤ 4) (hhigh e he)
        exact (by norm_num [rankExcess,discount,rankFactor] :
          (3:ℝ)/5 ≤ rankExcess 2 4).trans H
      have H := Finset.sum_le_sum (s:=two) (fun e he =>
        mul_le_mul_of_nonneg_right (Hrank e he) (hy e))
      rw [← Finset.mul_sum] at H
      have h0 : fourChoice two rank false = 0 := by
        unfold fourChoice
        exact if_pos (Or.inr (Or.inl hhigh))
      simpa [h0] using star_residual_four_cover_ranks u w G D hu' hw'.le hD0 H hG'
    · by_cases hlow : (two.filter fun e => rank e < 5).card ≤ 3
      · have h0 : fourChoice two rank false = 0 := by
          unfold fourChoice
          exact if_pos (Or.inr (Or.inr hlow))
        simpa [h0] using four_leaf_few_low_rank two y rank w G
          (fun e _ => hy e) hrank ht hlow hw'.le hu' hG
      · simp [fourChoice,hhigh,hlow]
        have H := star_residual_four u w G hu' hG'
        have HH := mul_le_mul_of_nonneg_left
          (show (1:ℝ)/160 ≤ D+1/160 by linarith only [hD0]) hM
        linarith only [H,HH]

/-- When the star is larger, *one* chosen nonnegative residual achieves
both exact analytic upper bounds pointwise. -/
theorem gain_grouped_large_leaf_loss (edges : E → Finset V) (x : E → ℝ) (c : V)
    (two large avoid : Finset E) (leaf : E → V) (rank : E → ℕ)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hpart : two ∪ large ∪ avoid = Finset.univ)
    (h₂ : ∀ e ∈ two, (edges e).card = 2 ∧ ({c,leaf e} : Finset V) = edges e)
    (h₃ : ∀ e ∈ large, 3 ≤ (edges e).card ∧ c ∈ edges e)
    (ha : ∀ e ∈ avoid, 3 ≤ (edges e).card ∧ c ∉ edges e)
    (hinj : Set.InjOn leaf (two : Set E)) (ht : 5 ≤ two.card)
    (hrank : ∀ e ∈ two, 2 ≤ rank e) :
    let y := edgeMass edges x
    let w := ∑ e ∈ avoid, y e
    let D := ∑ e ∈ two, rankCredit (rank e)*y e
    let G := gainReservedCliqueCost edges x-(1-(∑ e, y e))/3
    let t : ℝ := two.card
    let q : ℝ := (two.filter (fun e => rank e = 2)).card
    let m : ℝ := (max 4 (two.filter (fun e => rank e < 5)).card : ℕ)
    let R := max 0 ((t-4)/(3*t)-2*(25/126)*(t-q)/(3*t)+(25/126)^2*q*(t-q)/(12*t))
    let ρ := min R ((m-4)/(3*m))
    0 ≤ ρ ∧ G ≤ (1/3-w)*(D+ρ) := by
  dsimp only
  have HA := gain_mixed_star_large_residual edges x c two large avoid leaf rank hx hcl hpart h₂ h₃ ha hinj ht hrank
  have HB := gain_mixed_star_q_residual edges x c two large avoid leaf rank hx hcl hpart h₂ h₃ ha hinj ht hrank
  dsimp only at HA HB
  refine ⟨le_min (le_max_left _ _) ?_, ?_⟩
  · have hm : (4:ℝ) ≤ ((max 4 (two.filter (fun e => rank e < 5)).card : ℕ) : ℝ) := by
      exact_mod_cast (le_max_left 4 (two.filter (fun e => rank e < 5)).card)
    exact div_nonneg (sub_nonneg.mpr hm) (by positivity)
  · rcases le_total
      (max 0 (((two.card:ℝ)-4)/(3*two.card)-2*(25/126)*((two.card:ℝ)-(two.filter fun e => rank e = 2).card)/(3*two.card)+
        ((25/126):ℝ)^2*(two.filter fun e => rank e = 2).card*((two.card:ℝ)-(two.filter fun e => rank e = 2).card)/(12*two.card)))
      ((((max 4 (two.filter (fun e => rank e < 5)).card : ℕ):ℝ)-4) / (3*(max 4 (two.filter (fun e => rank e < 5)).card : ℕ))) with H | H
    · rw [min_eq_left H]
      exact HB
    · rw [min_eq_right H]
      exact HA

theorem ActualStarPartition.gain_reserved_localResidual_pays (S : ActualStarPartition ed)
    (x : E → ℝ) (rank : E → ℕ) (double : Bool) (hx : Feasible ed x)
    (hcl : ∀ e f, (ed e ∩ ed f).Nonempty)
    (hrank : ∀ e ∈ S.two, 2 ≤ rank e) (hdouble : double = true → S.two.card = 4) :
    let y := edgeMass ed x
    let w := ∑ e ∈ S.avoid, y e
    let D := ∑ e ∈ S.two, rankCredit (rank e)*y e
    let DD := if double then 2*w else 0
    gainReservedCliqueCost ed x-(1-(∑ e, y e))/3 ≤ (1/3-w)*(D+DD+S.localResidual rank double) := by
  dsimp only
  unfold ActualStarPartition.localResidual
  by_cases H : S.two.card = 4
  · rw [if_pos H]
    exact gain_grouped_four_leaf_loss ed x S.center S.two S.large S.avoid S.leaf rank double hx hcl
      S.partition S.two_form S.high_center S.high_avoid S.leaf_inj H hrank
  · rw [if_neg H]
    have Hd : double = false := by cases double <;> simp_all
    simp only [Hd,Bool.false_eq_true,if_false,add_zero]
    have H5 : 5 ≤ S.two.card := by have K := S.large_enough; omega
    exact (gain_grouped_large_leaf_loss ed x S.center S.two S.large S.avoid S.leaf rank hx hcl
      S.partition S.two_form S.high_center S.high_avoid S.leaf_inj H5 hrank).2

#print axioms ActualStarPartition.gain_reserved_localResidual_pays
end
end FKS
