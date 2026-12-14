import Suite.FKSStarCost
import Suite.FKSStarResidual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The main many-leaf residual estimate of §7 on actual clique incidence
data and covering ranks. The rank of each covering edge is supplied here;
the activation geometry is proved separately. -/
theorem mixed_star_large_residual (edges : E → Finset V) (x : E → ℝ) (c : V)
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
    let m := max 4 (two.filter (fun e => rank e < 5)).card
    cliqueCost edges x-(1-(∑ e, y e))/3 ≤ (1/3-w)*(D+((m:ℝ)-4)/(3*(m:ℝ))) := by
  dsimp only
  let y := edgeMass edges x
  let u := ∑ e ∈ two, y e
  let v := ∑ e ∈ large, y e
  let w := ∑ e ∈ avoid, y e
  let t : ℝ := two.card
  let cheap := two.filter (fun e => rank e < 5)
  let expensive := two.filter (fun e => 5 ≤ rank e)
  let M : ℝ := (max 4 cheap.card : ℕ)
  let D₀ := ∑ e ∈ expensive, y e
  let D := ∑ e ∈ two, rankCredit (rank e)*y e
  let A := ∑ z, (starLoad edges y c (two ∪ large) z)^2
  let B := ∑ z, (starLoad edges y c avoid z)^2
  let G := cliqueCost edges x-(1-(∑ e, y e))/3
  have hT : (5:ℝ) ≤ t := by
    change (5:ℝ) ≤ (two.card:ℝ)
    exact_mod_cast ht
  have hM : (4:ℝ) ≤ M := by
    change (4:ℝ) ≤ ((max 4 cheap.card : ℕ):ℝ)
    exact_mod_cast (le_max_left 4 cheap.card)
  have hMt : M ≤ t := by
    change ((max 4 cheap.card : ℕ):ℝ) ≤ (two.card:ℝ)
    exact_mod_cast (max_le (by omega : 4 ≤ two.card)
      (Finset.card_le_card (Finset.filter_subset _ _)) : max 4 cheap.card ≤ two.card)
  have hc₂ (e : E) (he : e ∈ two) : c ∈ edges e := by rw [←(h₂ e he).2]; simp
  have hc (e : E) (he : e ∈ two ∪ large) : c ∈ edges e :=
    (Finset.mem_union.mp he).elim (hc₂ e) (fun he => (h₃ e he).2)
  have ht' : two.Nonempty := Finset.card_pos.mp (by omega)
  have hl (e : E) (he : e ∈ two) : leaf e ≠ c ∧ leaf e ∈ edges e := by
    rw [←(h₂ e he).2]
    refine ⟨?_,by simp⟩
    intro H
    have hh := (h₂ e he).1
    rw [←(h₂ e he).2,H] at hh
    simp at hh
  have cover (e : E) (he : e ∈ avoid) (f : E) (hf : f ∈ two) : leaf f ∈ edges e := by
    obtain ⟨p,hp⟩ := hcl e f
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hp
    rw [←(h₂ f hf).2] at h2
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
  have ⟨hu,hu',_,hv⟩ := star_center_capacity edges x hx c two large hd
    (fun e he => ⟨(h₂ e he).1,hc₂ e he⟩) h₃
  change 0 ≤ u at hu
  change u ≤ 2/3 at hu'
  change v ≤ (9/14)*(2/3-u) at hv
  have hw : 0 ≤ w := Finset.sum_nonneg (fun e _ => hy e)
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg (fun e _ => hy e)
  have jEq : max 3 two.card = two.card := max_eq_right (by omega)
  have hw' : w < 1/3 := by
    have H := star_leaf_capacity edges x hx two avoid leaf ht'
      (Finset.disjoint_left.mpr (fun e he hf => (ha e hf).2 (hc₂ e he)))
      (fun e he => ⟨(h₂ e he).1,(hl e he).2⟩) hinj (fun e he => ⟨(ha e he).1,cover e he⟩)
    change w ≤ discount (max 3 two.card)*(1-3*u/(2*t)) at H
    rw [jEq] at H
    have H0 : 0 ≤ 3*u/(2*t) := div_nonneg (by linarith) (by linarith)
    have hgt := star_discount_le (by decide : 1 ≤ 5) ht
    have hg0 := star_discount_nonneg (by omega : 1 ≤ two.card)
    have HH := mul_le_mul_of_nonneg_left (show 1-3*u/(2*t) ≤ 1 by linarith) hg0
    have H3 : discount 5 < 1/3 := by norm_num [discount,rankFactor]
    exact (H.trans (HH.trans_eq (mul_one _))).trans_lt (hgt.trans_lt H3)
  have hUV : (∑ e ∈ cheap, y e) = u-D₀ := by
    have H := Finset.sum_filter_add_sum_filter_not (s := two) (p := fun e => rank e < 5) (f := y)
    simpa only [cheap,expensive,u,D₀,not_lt,eq_sub_iff_add_eq] using H
  have hD : D₀ ≤ D := by
    calc
      _ = ∑ e ∈ expensive, rankCredit (rank e)*y e := by
        apply Finset.sum_congr rfl
        intro e he
        rw [rankCredit_values.2.2.2 _ (Finset.mem_filter.mp he).2,one_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun e he _ => mul_nonneg (rankCredit_nonneg ((by decide : 1 ≤ 2).trans (hrank e he))) (hy e))
  have hab := star_leaf_loads edges y c (two ∪ large) avoid two leaf hy
    Finset.subset_union_left hinj hl cover
  change (∑ e ∈ two, (y e)^2) ≤ A ∧ t*w^2 ≤ B at hab
  have hSA : (u-D₀)^2/M ≤ A := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq cheap (fun _ : E => (1:ℝ)) y
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,hUV] at H
    have HH : (∑ e ∈ cheap, (y e)^2) ≤ A :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => sq_nonneg (y e))).trans hab.1
    have H' : ((cheap.card):ℝ) ≤ M := by
      change (cheap.card:ℝ) ≤ ((max 4 cheap.card : ℕ):ℝ)
      exact_mod_cast (le_max_right 4 cheap.card)
    apply (div_le_iff₀ (by linarith)).mpr
    have NN : 0 ≤ ∑ e ∈ cheap, (y e)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact H.trans ((mul_le_mul_of_nonneg_right H' NN).trans
      ((mul_le_mul_of_nonneg_left HH (by linarith : 0 ≤ M)).trans_eq (mul_comm M A)))
  have hs₁ : starSurcharge t ≤ 1/t := by
    unfold starSurcharge
    apply (div_le_div_iff₀ (star_den_pos _) (by linarith)).mpr
    ring_nf
    linarith
  have hs : starSurcharge t ≤ 4/(3*M) := hs₁.trans (by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith only [hMt,hT])
  have H := mixed_star_cost edges x c two large avoid leaf hx hcl hpart h₂ h₃ ha hinj
  change G ≤ 2*u/3+(13/21-(25/126)*u)*v+
    (1/3+starSurcharge ((max 3 two.card : ℕ):ℝ)-rankCredit (max 3 two.card)*u)*w-1/3-A-B+w^2 at H
  rw [jEq,rankCredit_values.2.2.2 _ ht,one_mul] at H
  have H₂ : G ≤ 2*u/3+(13/21-(25/126)*u)*v+(1/3+starSurcharge t-u)*w-
      1/3-(u-D₀)^2/M-(t-1)*w^2 := by
    change G ≤ 2*u/3+(13/21-(25/126)*u)*v+(1/3+starSurcharge t-u)*w-1/3-A-B+w^2 at H
    nlinarith only [H,hSA,hab.2]
  exact (star_residual_large u v w D₀ M t (starSurcharge t) G hu hu' hw hD₀ hM hMt hT hv hs H₂).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hD _) (sub_nonneg.mpr hw'.le))

#print axioms mixed_star_large_residual
end
end FKS
