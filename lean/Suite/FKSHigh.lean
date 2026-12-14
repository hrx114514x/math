import Suite.FKSCap
import Suite.FKSPartition

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

private def surcharge (t : ℝ) : ℝ := (t-1)/(t^2-t+1)

private theorem den_pos (t : ℝ) : 0 < t^2-t+1 := by
  nlinarith [sq_nonneg (t-1/2)]

private theorem surcharge_nonneg {t : ℝ} (h : 1 ≤ t) : 0 ≤ surcharge t :=
  div_nonneg (sub_nonneg.mpr h) (den_pos t).le

private theorem surcharge_anti {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    surcharge t ≤ surcharge s := by
  unfold surcharge
  apply (div_le_div_iff₀ (den_pos t) (den_pos s)).mpr
  have h : 0 ≤ (t-s)*((s-1)*(t-1)-1) := by
    apply mul_nonneg (sub_nonneg.mpr hst)
    nlinarith [mul_nonneg (show 0 ≤ s-2 by linarith) (show 0 ≤ t-2 by linarith)]
  nlinarith only [h]

private theorem discount_card_formula {k : ℕ} (hk : 1 ≤ k) :
    discount k = (k : ℝ)/((k:ℝ)^2-k+1) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply (eq_div_iff (ne_of_gt (den_pos (k:ℝ)))).mpr
  unfold discount
  rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt (rankFactor_pos hk))]
  unfold rankFactor
  field_simp [ne_of_gt hp] <;> ring

private theorem card_surcharge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * discount k - 1 = surcharge k := by
  rw [discount_card_formula hk]
  unfold surcharge
  field_simp [ne_of_gt (den_pos (k:ℝ))] <;> ring

private theorem discount_card_nonneg {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ discount k := by
  rw [discount_card_formula hk]
  exact div_nonneg (Nat.cast_nonneg _) (den_pos _).le

private theorem discount_card_le {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    discount k ≤ discount j := by
  rw [discount_card_formula hj, discount_card_formula (hj.trans hjk)]
  apply (div_le_div_iff₀ (den_pos _) (den_pos _)).mpr
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjk' : (j:ℝ) ≤ k := by exact_mod_cast hjk
  have h : 0 ≤ ((k:ℝ)-j)*((j:ℝ)*k-1) := by
    apply mul_nonneg (sub_nonneg.mpr hjk')
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-1 by linarith) (show 0 ≤ (k:ℝ)-1 by linarith)]
  nlinarith only [h]

private theorem high_of_regular_cap (cost Y a : ℝ) (hY : 0 ≤ Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1/3)
    (hlow : Y^2-Y ≤ cost) (hupp : cost ≤ a*Y*(1-Y)) :
    cost ≤ (1-Y)/3 := by
  have hY1 : Y ≤ 1 := by
    by_contra! h
    have h1 : 0 < Y*(Y-1) := mul_pos (by linarith) (by linarith)
    have h2 : a*Y*(1-Y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hY) (by linarith)
    nlinarith only [h1,h2,hlow,hupp]
  have haY : a*Y ≤ 1/3 := (mul_le_of_le_one_right ha hY1).trans ha'
  nlinarith [mul_le_mul_of_nonneg_right haY (sub_nonneg.mpr hY1)]

private theorem high_of_small_mass (cost Y a d : ℝ)
    (hY : 0 ≤ Y) (hY' : Y ≤ 1/2) (ha : a ≤ 2/7) (hd : 0 ≤ d)
    (hupp : cost ≤ a*Y-Y^2*d) : cost ≤ (1-Y)/3 := by
  nlinarith [mul_le_mul_of_nonneg_right ha hY, mul_nonneg (sq_nonneg Y) hd]

private theorem high_of_intermediate_three (cost Y a d : ℝ)
    (hY : 0 ≤ Y) (hY' : Y ≤ 4/7) (ha : a ≤ 2/7) (hd : 1/8 ≤ d)
    (hupp : cost ≤ a*Y-Y^2*d) : cost ≤ (1-Y)/3 := by
  have hv := mul_nonneg (show 0 ≤ 4/7-Y by linarith) (show 0 ≤ 4-Y by linarith)
  nlinarith [mul_le_mul_of_nonneg_right ha hY, mul_le_mul_of_nonneg_right hd (sq_nonneg Y)]

private theorem ratio_sum_ge {E : Type} [Fintype E]
    (g : E → ℝ) (W : E → E → ℝ) (hg : ∀ e, 0 < g e)
    (hw : ∀ e f, 0 ≤ W e f) (hs : ∀ e f, W e f = W f e) :
    (∑ e, ∑ f, W e f) ≤ ∑ e, ∑ f, (g e / g f) * W e f := by
  have hs2 : (∑ e, ∑ f, (g f / g e) * W e f) =
      ∑ e, ∑ f, (g e / g f) * W e f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    rw [hs e f]
  have hp (e f : E) : 2 * W e f ≤ (g e/g f)*W e f + (g f/g e)*W e f := by
    have hratio : (2:ℝ) ≤ g e / g f + g f / g e := by
      apply (mul_le_mul_right (mul_pos (hg e) (hg f))).mp
      have h : (g e / g f + g f / g e) * (g e*g f) = (g e)^2+(g f)^2 := by
        field_simp [ne_of_gt (hg e), ne_of_gt (hg f)] <;> ring
      rw [h]
      nlinarith only [sq_nonneg (g e-g f)]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hratio (hw e f)
  have hh := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) =>
      Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset E)) => hp e f))
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  rw [hs2] at hh
  linarith only [hh]

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Section 4's cost for the clique on the full edge index type.
For a particular clique one takes its subtype as the edge index type. -/
def cliqueCost (edges : E → Finset V) (x : E → ℝ) : ℝ :=
  internalCost (fun _ : E => ()) edges x

private theorem meeting_sum_clique (edges : E → Finset V) (x : E → ℝ)
    (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    (∑ e, ∑ f, meetingTerm edges x e f) = (∑ e, edgeMass edges x e)^2 := by
  simp_rw [meetingTerm, if_pos (hcl _ _), ← Finset.mul_sum, ← Finset.sum_mul, ← pow_two]

private theorem clique_cost_lower (edges : E → Finset V) (x : E → ℝ)
    (hne : ∀ e, (edges e).Nonempty) (hx : Feasible edges x)
    (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    (∑ e, edgeMass edges x e)^2 - (∑ e, edgeMass edges x e) ≤ cliqueCost edges x := by
  have h := partition_budget (fun _ : E => ()) edges x hne hx
  simpa [externalCost, budgetSurplus, cliqueCost, meeting_sum_clique edges x hcl] using h

private theorem clique_cost_upper (edges : E → Finset V) (x : E → ℝ) (k : ℕ)
    (hk : 2 ≤ k) (hmin : ∀ e, k ≤ (edges e).card)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    cliqueCost edges x ≤ surcharge k * (∑ e, edgeMass edges x e) +
      (∑ e, edgeMass edges x e)^2 - Moments edges (edgeMass edges x) := by
  let g (e : E) := discount (edges e).card
  let y := edgeMass edges x
  have hk1 (e : E) : 1 ≤ (edges e).card := (by omega : 1 ≤ k).trans (hmin e)
  have hg (e : E) : 0 < g e := div_pos one_pos (rankFactor_pos (hk1 e))
  have hy (e : E) : 0 ≤ y e := mul_nonneg (hg e).le (hx.1 e)
  let W (e f : E) := overlap edges e f * y e * y f
  have hw (e f : E) : 0 ≤ W e f :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hy e)) (hy f)
  have hsym (e f : E) : W e f = W f e := by
    have h : overlap edges e f = overlap edges f e := by simp [overlap, Finset.inter_comm]
    simp only [W, h]; ring
  have hov (e f : E) : overlapTerm edges x e f = (g e/g f)*W e f := by
    have hg' : discount (edges f).card ≠ 0 := ne_of_gt (hg f)
    simp only [overlapTerm,W,y,edgeMass,g]
    field_simp [hg'] <;> ring
  have hm : Moments edges y = ∑ e, ∑ f, W e f := by
    unfold Moments pointMass
    simpa only [W, ← overlap_dot] using gram_sum_of_squares (incidence edges) y
  have hs : (∑ e, (((edges e).card : ℝ) * discount (edges e).card - 1) * y e) ≤
      surcharge k * ∑ e, y e := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [card_surcharge (hk1 e)]
    exact mul_le_mul_of_nonneg_right
      (surcharge_anti (by exact_mod_cast (show 2 ≤ k by omega))
        (by exact_mod_cast hmin e)) (hy e)
  have hr := ratio_sum_ge g W hg hw hsym
  simp_rw [← hov] at hr
  rw [← hm] at hr
  unfold cliqueCost internalCost
  simp only [if_true,Finset.sum_sub_distrib,meeting_sum_clique edges x hcl]
  linarith only [hs,hr]

/-- The complete no-two-edge clique estimate, Lemma (high) in Section 4.
All hypotheses are finite combinatorics or the original vertex capacity;
there is no extra bound on moments or clique mass assumed. -/
theorem high_clique_cost (edges : E → Finset V) (x : E → ℝ)
    (hx : Feasible edges x) (hsize : ∀ e, 3 ≤ (edges e).card)
    (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    cliqueCost edges x ≤ (1-(∑ e, edgeMass edges x e))/3 := by
  classical
  by_cases hE : Nonempty E
  · obtain ⟨e₀,_,he₀⟩ := Finset.exists_min_image (Finset.univ : Finset E)
        (fun e => (edges e).card) (by obtain ⟨e⟩ := hE; exact ⟨e,Finset.mem_univ e⟩)
    let k := (edges e₀).card
    have hk : 3 ≤ k := hsize e₀
    have hmin (e : E) : k ≤ (edges e).card := he₀ e (Finset.mem_univ e)
    let y := edgeMass edges x
    let Y := ∑ e, y e
    let a := surcharge k
    let cost := cliqueCost edges x
    have ha0 : 0 ≤ a := surcharge_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
    have ha : a ≤ 2/7 := (surcharge_anti (show (2:ℝ) ≤ 3 by norm_num)
      (by exact_mod_cast hk : (3:ℝ) ≤ k)).trans (by norm_num [surcharge])
    have hne (e : E) : (edges e).Nonempty := Finset.card_pos.mp (by have hh := hsize e; omega)
    have hy (e : E) : 0 ≤ y e := mul_nonneg
      (discount_card_nonneg (by have h := hsize e; omega)) (hx.1 e)
    have hY : 0 ≤ Y := Finset.sum_nonneg (fun e _ => hy e)
    have hlow : Y^2-Y ≤ cost := clique_cost_lower edges x hne hx hcl
    have hupp : cost ≤ a*Y+Y^2-Moments edges y := clique_cost_upper edges x k (by omega) hmin hx hcl
    change cost ≤ (1-Y)/3
    by_cases hY0 : Y = 0
    · have hm : 0 ≤ Moments edges y := Finset.sum_nonneg (fun v _ => sq_nonneg _)
      rw [hY0] at hupp ⊢
      nlinarith only [hupp,hm]
    have hYp := lt_of_le_of_ne hY (Ne.symm hY0)
    let μ (e : E) := y e / Y
    have hμ0 (e : E) : 0 ≤ μ e := div_nonneg (hy e) hY
    have hμ1 : (∑ e, μ e) = 1 := by
      simp only [μ, ← Finset.sum_div]
      exact div_self hY0
    have hscale (e : E) : y e = Y * μ e := by
      simp only [μ]
      field_simp
    have hpoint (v : V) : pointMass edges y v = Y * pointMass edges μ v := by
      rw [pointMass, pointMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [hscale e]
      ring
    have hm : Moments edges y = Y^2 * Moments edges μ := by
      simp only [Moments,hpoint,mul_pow,Finset.mul_sum]
    let d := Moments edges μ-1
    have hd : 0 ≤ d := sub_nonneg.mpr (moments_ge_one edges μ hμ0 hμ1 hcl)
    have hu : cost ≤ a*Y-Y^2*d := by
      rw [hm] at hupp
      nlinarith only [hupp,show d = Moments edges μ-1 from rfl]
    have hload (v : V) : pointMass edges μ v ≤ discount k / Y := by
      apply (le_div_iff₀ hYp).mpr
      rw [mul_comm, ← hpoint]
      calc
        _ ≤ discount k * ∑ e ∈ Finset.univ.filter (fun e => v ∈ edges e), x e := by
          rw [Finset.mul_sum, Finset.sum_filter]
          unfold pointMass
          apply Finset.sum_le_sum
          intro e _
          by_cases h : v ∈ edges e
          · simp only [incidence,h,if_true,one_mul,y,edgeMass]
            exact mul_le_mul_of_nonneg_right
              (discount_card_le (by omega) (hmin e)) (hx.1 e)
          · simp [incidence,h]
        _ ≤ discount k := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx.2 v)
            (discount_card_nonneg (by omega : 1 ≤ k))
    have hg3 : discount k ≤ 3/7 :=
      (discount_card_le (by decide : 1 ≤ 3) hk).trans (by norm_num [discount,rankFactor])
    have regular (hc : ∀ v, pointMass edges μ v ≤ 3/4) : cost ≤ (1-Y)/3 := by
      have hh := capped_moment_three_quarters edges μ e₀ hk ⟨hμ0,hμ1,hc⟩ hcl
      have had : a ≤ d := by change 1 + surcharge k ≤ Moments edges μ at hh; dsimp [a,d]; linarith
      have ht : cost ≤ a*Y*(1-Y) := by
        nlinarith only [hu,mul_le_mul_of_nonneg_left had (sq_nonneg Y)]
      exact high_of_regular_cap cost Y a hY ha0 (ha.trans (by norm_num)) hlow ht
    by_cases hhalf : Y ≤ 1/2
    · exact high_of_small_mass cost Y a d hY hhalf ha hd hu
    by_cases h4 : 4/7 ≤ Y
    · apply regular
      intro v
      apply (hload v).trans
      apply (div_le_iff₀ hYp).mpr
      linarith only [hg3,h4]
    by_cases hk4 : 4 ≤ k
    · have hg4 : discount k ≤ 4/13 :=
        (discount_card_le (by decide : 1 ≤ 4) hk4).trans (by norm_num [discount,rankFactor])
      apply regular
      intro v
      apply (hload v).trans
      apply (div_le_iff₀ hYp).mpr
      linarith only [hg4,hhalf]
    · have hk3 : k = 3 := by omega
      have hs (v : V) : pointMass edges μ v ≤ 6/7 := by
        apply (hload v).trans
        apply (div_le_iff₀ hYp).mpr
        linarith only [hg3,hhalf]
      have hd8 : 1/8 ≤ d := by
        have hh := capped_moment_six_sevenths edges μ e₀ hk3 ⟨hμ0,hμ1,hs⟩ hcl
        unfold d
        linarith only [hh]
      exact high_of_intermediate_three cost Y a d hY (le_of_not_ge h4) ha hd8 hu
  · letI : IsEmpty E := ⟨fun e => hE ⟨e⟩⟩
    norm_num [cliqueCost,internalCost]


/-- The first mixed-clique case in Section 5. If every edge covers at
least two of a common three points, the overlap loss pays the full cost. -/
theorem triangle_cover_cost (edges : E → Finset V) (x : E → ℝ) (tri : Finset V)
    (htri : tri.card = 3) (hcover : ∀ e, 2 ≤ (edges e ∩ tri).card)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    cliqueCost edges x ≤ (1-(∑ e, edgeMass edges x e))/3 := by
  let y := edgeMass edges x
  let Y := ∑ e, y e
  let ℓ := pointMass edges y
  have hmin (e : E) : 2 ≤ (edges e).card :=
    (hcover e).trans (Finset.card_le_card Finset.inter_subset_left)
  have hne (e : E) : (edges e).Nonempty :=
    Finset.card_pos.mp (by have h := hmin e; omega)
  have hy (e : E) : 0 ≤ y e :=
    mul_nonneg (discount_card_nonneg (by have h := hmin e; omega)) (hx.1 e)
  have hY : 0 ≤ Y := Finset.sum_nonneg (fun e _ => hy e)
  have hlow := clique_cost_lower edges x hne hx hcl
  have hup := clique_cost_upper edges x 2 (by decide) hmin hx hcl
  have hmass : 2*Y ≤ ∑ v ∈ tri, ℓ v := by
    unfold ℓ pointMass Y
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e _
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (hy e)
    have h : (∑ v ∈ tri, incidence edges v e) = ((edges e ∩ tri).card : ℝ) := by
      simp [incidence, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
    rw [h]
    exact_mod_cast hcover e
  have hsch := Finset.sum_mul_sq_le_sq_mul_sq tri (fun _ : V => (1:ℝ)) ℓ
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, htri,
    Nat.cast_ofNat] at hsch
  have hp : (∑ v ∈ tri, ℓ v ^ 2) ≤ Moments edges y := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ tri) (fun v _ _ => sq_nonneg _)
  have hz : 0 ≤ ∑ v ∈ tri, ℓ v := by linarith only [hmass,hY]
  have hsq : (2*Y)^2 ≤ (∑ v ∈ tri, ℓ v)^2 := (sq_le_sq₀ (by linarith) hz).mpr hmass
  have hc : cliqueCost edges x ≤ (1/3)*Y*(1-Y) := by
    change cliqueCost edges x ≤ surcharge 2*Y+Y^2-Moments edges y at hup
    norm_num [surcharge] at hup
    nlinarith only [hup, hsch, hp, hsq]
  exact high_of_regular_cap _ Y (1/3) hY (by norm_num) le_rfl hlow hc

/-- Three actual size-two edges forming a triangle force every clique
edge to contain at least two of its three vertices. This discharges the
geometric premise in `triangle_cover_cost`. -/
theorem triangle_clique_cost (edges : E → Finset V) (x : E → ℝ)
    (p q r : V) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (epq epr eqr : E)
    (H₁ : edges epq = {p,q}) (H₂ : edges epr = {p,r}) (H₃ : edges eqr = {q,r})
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    cliqueCost edges x ≤ (1-(∑ e, edgeMass edges x e))/3 := by
  let tri : Finset V := {p,q,r}
  have htri : tri.card = 3 := by simp [tri,hpq,hpr,hqr]
  apply triangle_cover_cost edges x tri htri _ hx hcl
  intro e
  have meet (f : E) (v w : V) (hf : edges f = {v,w}) : v ∈ edges e ∨ w ∈ edges e := by
    obtain ⟨i,hi⟩ := hcl e f
    have his := (Finset.mem_inter.mp hi)
    rw [hf] at his
    have he : i = v ∨ i = w := by simpa using his.2
    rcases he with rfl | rfl
    · exact Or.inl his.1
    · exact Or.inr his.1
  have enough (v w : V) (hn : v ≠ w)
      (hv : v ∈ edges e) (hw : w ∈ edges e) (hv' : v ∈ tri) (hw' : w ∈ tri) :
      2 ≤ (edges e ∩ tri).card := by
    have H : ({v,w} : Finset V) ⊆ edges e ∩ tri := by
      intro i hi
      have hh : i = v ∨ i = w := by simpa using hi
      rcases hh with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hv,hv'⟩
      · exact Finset.mem_inter.mpr ⟨hw,hw'⟩
    simpa [hn] using Finset.card_le_card H
  have pT : p ∈ tri := by simp [tri]
  have qT : q ∈ tri := by simp [tri]
  have rT : r ∈ tri := by simp [tri]
  by_cases hp : p ∈ edges e
  · rcases meet eqr q r H₃ with hq | hr
    · exact enough p q hpq hp hq pT qT
    · exact enough p r hpr hp hr pT rT
  · exact enough q r hqr ((meet epq p q H₁).resolve_left hp)
      ((meet epr p r H₂).resolve_left hp) qT rT

#print axioms high_clique_cost
#print axioms triangle_clique_cost

/-- The center capacities in (starcap): the center must pay for all
its two-edges as well as the larger center-containing members. -/
theorem star_center_capacity (edges : E → Finset V) (x : E → ℝ)
    (hx : Feasible edges x) (center : V) (two large : Finset E)
    (hdis : Disjoint two large)
    (ht : ∀ e ∈ two, (edges e).card = 2 ∧ center ∈ edges e)
    (hl : ∀ e ∈ large, 3 ≤ (edges e).card ∧ center ∈ edges e) :
    let u := ∑ e ∈ two, edgeMass edges x e
    let v := ∑ e ∈ large, edgeMass edges x e
    0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ v ∧ v ≤ (9/14)*(2/3-u) := by
  dsimp
  let u := ∑ e ∈ two, edgeMass edges x e
  let v := ∑ e ∈ large, edgeMass edges x e
  have h₂ : u = (2/3)*∑ e ∈ two, x e := by
    unfold u
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    norm_num [edgeMass, (ht e he).1, discount, rankFactor]
  have h₃ : v ≤ (3/7)*∑ e ∈ large, x e := by
    unfold v
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have he' := discount_card_le (by decide : 1 ≤ 3) (hl e he).1
    exact mul_le_mul_of_nonneg_right
      (he'.trans (by norm_num [discount,rankFactor])) (hx.1 e)
  have hu : 0 ≤ u := by
    rw [h₂]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => hx.1 i))
  have hv : 0 ≤ v := Finset.sum_nonneg (fun e he =>
    mul_nonneg (discount_card_nonneg (by have h := (hl e he).1; omega)) (hx.1 e))
  have hc : (∑ e ∈ two, x e)+(∑ e ∈ large, x e) ≤ 1 := by
    rw [← Finset.sum_union hdis]
    apply le_trans _ (hx.2 center)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hx.1 e)
    intro e he
    apply Finset.mem_filter.mpr
    rcases Finset.mem_union.mp he with ht' | hl'
    · exact ⟨Finset.mem_univ e,(ht e ht').2⟩
    · exact ⟨Finset.mem_univ e,(hl e hl').2⟩
  have hw : (3/2)*u+(7/3)*v ≤ 1 := by linarith only [h₂,h₃,hc]
  exact ⟨hu, by linarith only [hw,hv], hv, by linarith only [hw]⟩

#print axioms star_center_capacity

/-- The avoiding mass in (starcap). The heaviest two-edge takes at least
the average weight at its leaf; an avoiding edge contains every leaf. -/
theorem star_leaf_capacity (edges : E → Finset V) (x : E → ℝ)
    (hx : Feasible edges x) (two avoid : Finset E) (leaf : E → V)
    (htwo : two.Nonempty) (hdis : Disjoint two avoid)
    (ht : ∀ e ∈ two, (edges e).card = 2 ∧ leaf e ∈ edges e)
    (hinj : Set.InjOn leaf (two : Set E))
    (ha : ∀ e ∈ avoid, 3 ≤ (edges e).card ∧ ∀ f ∈ two, leaf f ∈ edges e) :
    let u := ∑ e ∈ two, edgeMass edges x e
    let w := ∑ e ∈ avoid, edgeMass edges x e
    let t := two.card
    w ≤ discount (max 3 t) * (1-3*u/(2*(t:ℝ))) := by
  dsimp only
  let u := ∑ e ∈ two, edgeMass edges x e
  let w := ∑ e ∈ avoid, edgeMass edges x e
  let t := two.card
  let j := max 3 t
  have hj : 1 ≤ j := (by decide : 1 ≤ 3).trans (le_max_left _ _)
  have hca : ∀ e ∈ avoid, j ≤ (edges e).card := by
    intro e he
    apply max_le (ha e he).1
    have ht' : two.image leaf ⊆ edges e := by
      intro v hv
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
      exact (ha e he).2 f hf
    simpa only [Finset.card_image_of_injOn hinj] using Finset.card_le_card ht'
  obtain ⟨f,hf,hmax⟩ := Finset.exists_max_image two x htwo
  have h₂ : u = (2/3)*∑ e ∈ two, x e := by
    unfold u
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    norm_num [edgeMass, (ht e he).1, discount, rankFactor]
  have hbound : (∑ e ∈ two, x e) ≤ (t:ℝ)*x f := by
    calc
      _ ≤ ∑ e ∈ two, x f := Finset.sum_le_sum (fun e he => hmax e he)
      _ = _ := by simp [t, nsmul_eq_mul]
  have hpos : (0:ℝ) < t := by
    exact_mod_cast (Finset.card_pos.mpr htwo)
  have hheavy : 3*u/(2*(t:ℝ)) ≤ x f := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [h₂,hbound]
  have hfn : f ∉ avoid := fun h => (Finset.disjoint_left.mp hdis) hf h
  have hbudget : x f+(∑ e ∈ avoid, x e) ≤ 1 := by
    rw [← Finset.sum_insert hfn]
    apply le_trans _ (hx.2 (leaf f))
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hx.1 e)
    intro e he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ e,?_⟩
    rcases Finset.mem_insert.mp he with heq | he
    · rw [heq]; exact (ht f hf).2
    · exact (ha e he).2 f hf
  have hW : w ≤ discount j * (∑ e ∈ avoid, x e) := by
    unfold w
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_right (discount_card_le hj (hca e he)) (hx.1 e)
  exact hW.trans (mul_le_mul_of_nonneg_left (by linarith only [hheavy,hbudget])
    (discount_card_nonneg hj))

#print axioms star_leaf_capacity

end
end FKS
