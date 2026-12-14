import Suite.FKSStarLeafVariance

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Section 7's sharper equation (rq) on an actual mixed clique, given the
covering ranks of all leaves. No abstract variance or credit premise. -/
theorem mixed_star_q_residual (edges : E → Finset V) (x : E → ℝ) (c : V)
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
    let t : ℝ := two.card
    let q : ℝ := (two.filter (fun e => rank e = 2)).card
    let R := max 0 ((t-4)/(3*t)-2*(25/126)*(t-q)/(3*t)+(25/126)^2*q*(t-q)/(12*t))
    cliqueCost edges x-(1-(∑ e, y e))/3 ≤ (1/3-w)*(D+R) := by
  dsimp only
  let y := edgeMass edges x
  let u := ∑ e ∈ two, y e
  let v := ∑ e ∈ large, y e
  let w := ∑ e ∈ avoid, y e
  let t : ℝ := two.card
  let D := ∑ e ∈ two, rankCredit (rank e)*y e
  let A := ∑ z, (starLoad edges y c (two ∪ large) z)^2
  let B := ∑ z, (starLoad edges y c avoid z)^2
  let G := cliqueCost edges x-(1-(∑ e, y e))/3
  let V₀ := ∑ e ∈ two, (y e-u/t)^2
  have hT : (5:ℝ) ≤ t := by
    change (5:ℝ) ≤ (two.card:ℝ)
    exact_mod_cast ht
  have htp : 0 < t := by linarith only [hT]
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
  have hab := star_leaf_loads edges y c (two ∪ large) avoid two leaf hy
    Finset.subset_union_left hinj hl cover
  change (∑ e ∈ two, (y e)^2) ≤ A ∧ t*w^2 ≤ B at hab
  have Hvar := leaf_variance_decompose two y ht'
  change (∑ e ∈ two, (y e)^2) = u^2/t+V₀ at Hvar
  rw [Hvar] at hab
  have hSA : 1/t*u^2+V₀ ≤ A := by
    have H : 1/t*u^2 = u^2/t := by ring
    rw [H]
    exact hab.1
  have hSB : 5*w^2 ≤ B := (mul_le_mul_of_nonneg_right hT (sq_nonneg w)).trans hab.2
  have hs₁ : starSurcharge t ≤ 1/t := by
    unfold starSurcharge
    apply (div_le_div_iff₀ (star_den_pos _) htp).mpr
    ring_nf
    linarith
  have hs : starSurcharge t ≤ (4/3)*(1/t) := hs₁.trans (by
    have H : 0 ≤ 1/t := div_nonneg one_pos.le htp.le
    linarith only [H])
  have H := mixed_star_cost edges x c two large avoid leaf hx hcl hpart h₂ h₃ ha hinj
  change G ≤ 2*u/3+(13/21-(25/126)*u)*v+
    (1/3+starSurcharge ((max 3 two.card : ℕ):ℝ)-rankCredit (max 3 two.card)*u)*w-1/3-A-B+w^2 at H
  rw [jEq,rankCredit_values.2.2.2 _ ht,one_mul] at H
  have H₂ : G ≤ 2*u/3+(13/21-(25/126)*u)*v+(1/3+starSurcharge t-u)*w-
      1/3-(1/t)*u^2-V₀-4*w^2 := by
    change G ≤ 2*u/3+(13/21-(25/126)*u)*v+(1/3+starSurcharge t-u)*w-1/3-A-B+w^2 at H
    linarith only [H,hSA,hSB]
  have HB := star_residual_variance u v w (1/t) (starSurcharge t) G V₀ hu hu' hw hw'
    (div_nonneg one_pos.le htp.le) (one_div_le_one_div_of_le (by norm_num) hT)
    (Finset.sum_nonneg (fun e _ => sq_nonneg _)) hv hs H₂
  have hr : 1/3-(4/3)*(1/t) = (t-4)/(3*t) := by
    field_simp [ne_of_gt htp]
    <;> ring
  rw [hr] at HB
  have HX := covered_rank_q_residual two y rank (G/(1/3-w)) ht' (fun e _ => hy e) hrank hu' HB
  change G ≤ (1/3-w)*(D+_)
  rw [mul_comm (1/3-w)]
  apply (div_le_iff₀ (sub_pos.mpr hw')).mp
  change G / (1/3-w) ≤ (∑ e ∈ two, rankCredit (rank e) * y e) + _
  dsimp only at HX
  linarith only [HX]

#print axioms mixed_star_q_residual
end
end FKS
