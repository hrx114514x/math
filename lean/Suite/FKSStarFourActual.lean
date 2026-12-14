import Suite.FKSStarCost
import Suite.FKSStarResidual

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The actual four-leaf star envelope from Section 7, including the
complete individual-leaf square sum and the original capacities. -/
theorem mixed_star_four_envelope (edges : E → Finset V) (x : E → ℝ) (c : V)
    (two large avoid : Finset E) (leaf : E → V)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hpart : two ∪ large ∪ avoid = Finset.univ)
    (h₂ : ∀ e ∈ two, (edges e).card = 2 ∧ ({c,leaf e} : Finset V) = edges e)
    (h₃ : ∀ e ∈ large, 3 ≤ (edges e).card ∧ c ∈ edges e)
    (ha : ∀ e ∈ avoid, 3 ≤ (edges e).card ∧ c ∉ edges e)
    (hinj : Set.InjOn leaf (two : Set E)) (ht : two.card = 4) :
    let y := edgeMass edges x
    let u := ∑ e ∈ two, y e
    let w := ∑ e ∈ avoid, y e
    let G := cliqueCost edges x-(1-(∑ e, y e))/3
    0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ w ∧ w < 1/3 ∧
      G ≤ LeanSuite.FKSFourLeaf.envelope u w-∑ e ∈ two, (y e)^2 := by
  dsimp only
  let y := edgeMass edges x
  let u := ∑ e ∈ two, y e
  let v := ∑ e ∈ large, y e
  let w := ∑ e ∈ avoid, y e
  let A := ∑ z, (starLoad edges y c (two ∪ large) z)^2
  let B := ∑ z, (starLoad edges y c avoid z)^2
  let G := cliqueCost edges x-(1-(∑ e, y e))/3
  have hc (e : E) (he : e ∈ two) : c ∈ edges e := by rw [← (h₂ e he).2]; simp
  have ht' : two.Nonempty := Finset.card_pos.mp (by omega)
  have hl (e : E) (he : e ∈ two) : leaf e ≠ c ∧ leaf e ∈ edges e := by
    rw [← (h₂ e he).2]
    refine ⟨?_,by simp⟩
    intro H
    have hh := (h₂ e he).1
    rw [← (h₂ e he).2,H] at hh
    simp at hh
  have cover (e : E) (he : e ∈ avoid) (f : E) (hf : f ∈ two) : leaf f ∈ edges e := by
    obtain ⟨p,hp⟩ := hcl e f
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hp
    rw [← (h₂ f hf).2] at h2
    have hp' : p = c ∨ p = leaf f := by simpa using h2
    rcases hp' with rfl | rfl
    · exact ((ha e he).2 h1).elim
    · exact h1
  have hy (e : E) : 0 ≤ y e := by
    have hn : 1 ≤ (edges e).card := Finset.card_pos.mpr (by
      obtain ⟨p,hp⟩ := hcl e e
      exact ⟨p,(Finset.mem_inter.mp hp).1⟩)
    exact mul_nonneg (star_discount_nonneg hn) (hx.1 e)
  have hd : Disjoint two large := Finset.disjoint_left.mpr (fun e he hf => by
    have h1 := (h₂ e he).1
    have h2 := (h₃ e hf).1
    omega)
  have cap := star_center_capacity edges x hx c two large hd
    (fun e he => ⟨(h₂ e he).1,hc e he⟩) h₃
  change 0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ v ∧ v ≤ (9/14)*(2/3-u) at cap
  obtain ⟨hu,hu',_,hv⟩ := cap
  have hw : 0 ≤ w := Finset.sum_nonneg (fun e _ => hy e)
  have H := star_leaf_capacity edges x hx two avoid leaf ht'
    (Finset.disjoint_left.mpr (fun e he hf => (ha e hf).2 (hc e he)))
    (fun e he => ⟨(h₂ e he).1,(hl e he).2⟩) hinj (fun e he => ⟨(ha e he).1,cover e he⟩)
  change w ≤ discount (max 3 two.card)*(1-3*u/(2*(two.card:ℝ))) at H
  norm_num [ht,discount,rankFactor] at H
  have hw' : w < 1/3 := by linarith only [H,hu]
  have hab := star_leaf_loads edges y c (two ∪ large) avoid two leaf hy
    Finset.subset_union_left hinj hl cover
  change (∑ e ∈ two, (y e)^2) ≤ A ∧ (two.card:ℝ)*w^2 ≤ B at hab
  have hB : 4*w^2 ≤ B := by simpa [ht] using hab.2
  have H := mixed_star_cost edges x c two large avoid leaf hx hcl hpart h₂ h₃ ha hinj
  change G ≤ 2*u/3+(13/21-(25/126)*u)*v+
    (1/3+starSurcharge ((max 3 two.card : ℕ):ℝ)-rankCredit (max 3 two.card)*u)*w-1/3-A-B+w^2 at H
  rw [ht,show max 3 4 = 4 by decide,rankCredit_values.2.2.1] at H
  norm_num [starSurcharge] at H
  have HV := mul_le_mul_of_nonneg_left hv (show 0 ≤ 13/21-(25/126)*u by linarith only [hu'])
  refine ⟨hu,hu',hw,hw',?_⟩
  change G ≤ LeanSuite.FKSFourLeaf.envelope u w-∑ e ∈ two, (y e)^2
  unfold LeanSuite.FKSFourLeaf.envelope
  nlinarith only [H,HV,hab.1,hB]

/-- Four-leaf exception: no residual is needed with at most three leaves
covered by low ranks. Each high-rank leaf receives its full weighted
credit and the fourth leaf's mass is not discarded. -/
theorem four_leaf_few_low_rank
    (two : Finset E) (y : E → ℝ) (rank : E → ℕ) (w G : ℝ)
    (hy : ∀ e ∈ two, 0 ≤ y e) (hrank : ∀ e ∈ two, 2 ≤ rank e)
    (ht : two.card = 4) (hm : (two.filter (fun e => rank e < 5)).card ≤ 3)
    (hw : w ≤ 1/3) (hu : (∑ e ∈ two, y e) ≤ 2/3)
    (hG : G ≤ LeanSuite.FKSFourLeaf.envelope (∑ e ∈ two, y e) w-∑ e ∈ two, (y e)^2) :
    G ≤ (1/3-w)*(∑ e ∈ two, rankCredit (rank e)*y e) := by
  let u := ∑ e ∈ two, y e
  let low := two.filter (fun e => rank e < 5)
  let high := two.filter (fun e => 5 ≤ rank e)
  let D₀ := ∑ e ∈ high, y e
  let D := ∑ e ∈ two, rankCredit (rank e)*y e
  let Q := ∑ e ∈ two, (y e)^2
  have hw' : 0 ≤ 1/3-w := sub_nonneg.mpr hw
  have hD : D₀ ≤ D := by
    calc
      _ = ∑ e ∈ high, rankCredit (rank e)*y e := by
        apply Finset.sum_congr rfl
        intro e he
        rw [rankCredit_values.2.2.2 _ (Finset.mem_filter.mp he).2,one_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun e he _ => mul_nonneg (rankCredit_nonneg ((by decide : 1 ≤ 2).trans (hrank e he))) (hy e he))
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun e he =>
    mul_nonneg (rankCredit_nonneg ((by decide : 1 ≤ 2).trans (hrank e he))) (hy e he))
  have hsub : (∑ e ∈ low, y e) = u-D₀ := by
    have H := Finset.sum_filter_add_sum_filter_not (s := two) (p := fun e => rank e < 5) (f := y)
    simpa only [low,high,u,D₀,not_lt,eq_sub_iff_add_eq] using H
  have hQ : (u-D₀)^2/3 ≤ Q := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq low (fun _ : E => (1:ℝ)) y
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,hsub] at H
    have HU : (∑ e ∈ low, (y e)^2) ≤ Q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => sq_nonneg (y e))
    have hc : (low.card:ℝ) ≤ 3 := by exact_mod_cast hm
    have hn : 0 ≤ ∑ e ∈ low, (y e)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    apply (div_le_iff₀ (by norm_num)).mpr
    exact H.trans ((mul_le_mul_of_nonneg_right hc hn).trans
      ((mul_le_mul_of_nonneg_left HU (by norm_num : (0:ℝ) ≤ 3)).trans_eq (mul_comm _ _)))
  have hAvg : u^2/4 ≤ Q := by
    have H := star_leaf_square_average two y (Finset.card_pos.mp (by omega))
    simpa [ht] using H
  change G ≤ LeanSuite.FKSFourLeaf.envelope u w-Q at hG
  change u ≤ 2/3 at hu
  change G ≤ (1/3-w)*D
  by_cases H : u ≤ 1/3
  · have HH := LeanSuite.FKSFourLeaf.low_u u w H
    exact (show G ≤ 0 by linarith only [HH,hG,hAvg]).trans (mul_nonneg hw' hD0)
  · have HH := LeanSuite.FKSFourLeaf.few_low_rank_coverers u w (le_of_not_ge H) hu
    have H1 : u*(1/3-w)-(3/4)*(1/3-w)^2 ≤ (u-D₀)^2/3+(1/3-w)*D₀ := by
      nlinarith only [sq_nonneg ((u-D₀)-(3/2)*(1/3-w))]
    have KG := mul_le_mul_of_nonneg_left hD hw'
    nlinarith only [HH,H1,KG,hQ,hG]

#print axioms mixed_star_four_envelope
#print axioms four_leaf_few_low_rank
end
end FKS
