import Suite.FKSGroupGainExternalReserve

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

private def gain_surcharge (t : ℝ) : ℝ := (t-1)/(t^2-t+1)

private theorem gain_den_pos (t : ℝ) : 0 < t^2-t+1 := by
  nlinarith [sq_nonneg (t-1/2)]

private theorem gain_surcharge_nonneg {t : ℝ} (h : 1 ≤ t) : 0 ≤ gain_surcharge t :=
  div_nonneg (sub_nonneg.mpr h) (gain_den_pos t).le

private theorem gain_surcharge_anti {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    gain_surcharge t ≤ gain_surcharge s := by
  unfold gain_surcharge
  apply (div_le_div_iff₀ (gain_den_pos t) (gain_den_pos s)).mpr
  have h : 0 ≤ (t-s)*((s-1)*(t-1)-1) := by
    apply mul_nonneg (sub_nonneg.mpr hst)
    nlinarith [mul_nonneg (show 0 ≤ s-2 by linarith) (show 0 ≤ t-2 by linarith)]
  nlinarith only [h]

private theorem gain_discount_card_formula {k : ℕ} (hk : 1 ≤ k) :
    discount k = (k : ℝ)/((k:ℝ)^2-k+1) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply (eq_div_iff (ne_of_gt (gain_den_pos (k:ℝ)))).mpr
  unfold discount
  rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt (rankFactor_pos hk))]
  unfold rankFactor
  field_simp [ne_of_gt hp] <;> ring

private theorem gain_card_surcharge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * discount k - 1 = gain_surcharge k := by
  rw [gain_discount_card_formula hk]
  unfold gain_surcharge
  field_simp [ne_of_gt (gain_den_pos (k:ℝ))] <;> ring

private theorem gain_discount_card_nonneg {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ discount k := by
  rw [gain_discount_card_formula hk]
  exact div_nonneg (Nat.cast_nonneg _) (gain_den_pos _).le

private theorem gain_discount_card_le {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    discount k ≤ discount j := by
  rw [gain_discount_card_formula hj, gain_discount_card_formula (hj.trans hjk)]
  apply (div_le_div_iff₀ (gain_den_pos _) (gain_den_pos _)).mpr
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjk' : (j:ℝ) ≤ k := by exact_mod_cast hjk
  have h : 0 ≤ ((k:ℝ)-j)*((j:ℝ)*k-1) := by
    apply mul_nonneg (sub_nonneg.mpr hjk')
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-1 by linarith) (show 0 ≤ (k:ℝ)-1 by linarith)]
  nlinarith only [h]

private theorem gain_high_of_regular_cap (cost Y a : ℝ) (hY : 0 ≤ Y)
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

private theorem gain_high_of_small_mass (cost Y a d : ℝ)
    (hY : 0 ≤ Y) (hY' : Y ≤ 1/2) (ha : a ≤ 2/7) (hd : 0 ≤ d)
    (hupp : cost ≤ a*Y-Y^2*d) : cost ≤ (1-Y)/3 := by
  nlinarith [mul_le_mul_of_nonneg_right ha hY, mul_nonneg (sq_nonneg Y) hd]

private theorem gain_high_of_intermediate_three (cost Y a d : ℝ)
    (hY : 0 ≤ Y) (hY' : Y ≤ 4/7) (ha : a ≤ 2/7) (hd : 1/8 ≤ d)
    (hupp : cost ≤ a*Y-Y^2*d) : cost ≤ (1-Y)/3 := by
  have hv := mul_nonneg (show 0 ≤ 4/7-Y by linarith) (show 0 ≤ 4-Y by linarith)
  nlinarith [mul_le_mul_of_nonneg_right ha hY, mul_le_mul_of_nonneg_right hd (sq_nonneg Y)]

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
def gainInternalReserve (edges : E → Finset V) (x : E → ℝ) : ℝ :=
  ∑ e,∑ f,(gainStaticRankReserve (edges e).card (edges f).card/2)*
      edgeMass edges x e*edgeMass edges x f

def gainReservedCliqueCost (edges : E → Finset V) (x : E → ℝ) : ℝ :=
  cliqueCost edges x+gainInternalReserve edges x

theorem gainInternalReserve_nonneg (edges : E → Finset V) (x : E → ℝ)
    (hmin : ∀ e,1 ≤ (edges e).card) (hx : ∀ e,0≤x e) :
    0≤gainInternalReserve edges x := by
  unfold gainInternalReserve
  exact Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun f _ =>
    mul_nonneg (mul_nonneg (div_nonneg (gainStaticRankReserve_nonneg (hmin e) (hmin f)) (by norm_num))
      (mul_nonneg (star_discount_nonneg (hmin e)) (hx e)))
      (mul_nonneg (star_discount_nonneg (hmin f)) (hx f))))


private theorem gain_meeting_sum_clique (edges : E → Finset V) (x : E → ℝ)
    (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    (∑ e, ∑ f, meetingTerm edges x e f) = (∑ e, edgeMass edges x e)^2 := by
  simp_rw [meetingTerm, if_pos (hcl _ _), ← Finset.mul_sum, ← Finset.sum_mul, ← pow_two]

private theorem gain_clique_cost_lower (edges : E → Finset V) (x : E → ℝ)
    (hne : ∀ e, (edges e).Nonempty) (hx : Feasible edges x)
    (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    (∑ e, edgeMass edges x e)^2 - (∑ e, edgeMass edges x e) ≤ gainReservedCliqueCost edges x := by
  have h := partition_budget (fun _ : E => ()) edges x hne hx
  have H : (∑ e,edgeMass edges x e)^2-(∑ e,edgeMass edges x e)≤cliqueCost edges x := by
    simpa [externalCost,budgetSurplus,cliqueCost,gain_meeting_sum_clique edges x hcl] using h
  unfold gainReservedCliqueCost
  linarith only [H,gainInternalReserve_nonneg edges x (fun e => (hne e).card_pos) hx.1]

private theorem gain_clique_cost_upper (edges : E → Finset V) (x : E → ℝ) (k : ℕ)
    (hk : 2 ≤ k) (hmin : ∀ e, k ≤ (edges e).card)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    gainReservedCliqueCost edges x ≤ gain_surcharge k * (∑ e, edgeMass edges x e) +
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
      gain_surcharge k * ∑ e, y e := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [gain_card_surcharge (hk1 e)]
    exact mul_le_mul_of_nonneg_right
      (gain_surcharge_anti (by exact_mod_cast (show 2 ≤ k by omega))
        (by exact_mod_cast hmin e)) (hy e)
  have HC (e f : E) :
      gainStaticRankReserve (edges e).card (edges f).card/2+
        gainStaticRankReserve (edges f).card (edges e).card/2≤rankExcess (edges e).card (edges f).card := by
    rw [gainStaticRankReserve_symm (edges e).card (edges f).card]
    unfold gainStaticRankReserve
    split
    · have H := rankExcess_nonneg (hk1 e) (hk1 f)
      have HL : max (rankExcess (edges e).card (edges f).card-1) 0≤rankExcess (edges e).card (edges f).card :=
        max_le (by linarith) H
      linarith only [HL]
    · linarith
  have HR := weighted_overlap_charges edges x
    (fun e f => gainStaticRankReserve (edges e).card (edges f).card/2) hx.1 hk1 hcl HC
  change Moments edges y+gainInternalReserve edges x ≤ _ at HR
  unfold gainReservedCliqueCost cliqueCost internalCost
  simp only [if_true,Finset.sum_sub_distrib,gain_meeting_sum_clique edges x hcl]
  linarith only [hs,HR]

/-- The complete no-two-edge clique estimate, Lemma (high) in Section 4.
All hypotheses are finite combinatorics or the original vertex capacity;
there is no extra bound on moments or clique mass assumed. -/
theorem gain_high_reserved_clique_cost (edges : E → Finset V) (x : E → ℝ)
    (hx : Feasible edges x) (hsize : ∀ e, 3 ≤ (edges e).card)
    (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    gainReservedCliqueCost edges x ≤ (1-(∑ e, edgeMass edges x e))/3 := by
  classical
  by_cases hE : Nonempty E
  · obtain ⟨e₀,_,he₀⟩ := Finset.exists_min_image (Finset.univ : Finset E)
        (fun e => (edges e).card) (by obtain ⟨e⟩ := hE; exact ⟨e,Finset.mem_univ e⟩)
    let k := (edges e₀).card
    have hk : 3 ≤ k := hsize e₀
    have hmin (e : E) : k ≤ (edges e).card := he₀ e (Finset.mem_univ e)
    let y := edgeMass edges x
    let Y := ∑ e, y e
    let a := gain_surcharge k
    let cost := gainReservedCliqueCost edges x
    have ha0 : 0 ≤ a := gain_surcharge_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
    have ha : a ≤ 2/7 := (gain_surcharge_anti (show (2:ℝ) ≤ 3 by norm_num)
      (by exact_mod_cast hk : (3:ℝ) ≤ k)).trans (by norm_num [gain_surcharge])
    have hne (e : E) : (edges e).Nonempty := Finset.card_pos.mp (by have hh := hsize e; omega)
    have hy (e : E) : 0 ≤ y e := mul_nonneg
      (gain_discount_card_nonneg (by have h := hsize e; omega)) (hx.1 e)
    have hY : 0 ≤ Y := Finset.sum_nonneg (fun e _ => hy e)
    have hlow : Y^2-Y ≤ cost := gain_clique_cost_lower edges x hne hx hcl
    have hupp : cost ≤ a*Y+Y^2-Moments edges y := gain_clique_cost_upper edges x k (by omega) hmin hx hcl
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
              (gain_discount_card_le (by omega) (hmin e)) (hx.1 e)
          · simp [incidence,h]
        _ ≤ discount k := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx.2 v)
            (gain_discount_card_nonneg (by omega : 1 ≤ k))
    have hg3 : discount k ≤ 3/7 :=
      (gain_discount_card_le (by decide : 1 ≤ 3) hk).trans (by norm_num [discount,rankFactor])
    have regular (hc : ∀ v, pointMass edges μ v ≤ 3/4) : cost ≤ (1-Y)/3 := by
      have hh := capped_moment_three_quarters edges μ e₀ hk ⟨hμ0,hμ1,hc⟩ hcl
      have had : a ≤ d := by change 1 + gain_surcharge k ≤ Moments edges μ at hh; dsimp [a,d]; linarith
      have ht : cost ≤ a*Y*(1-Y) := by
        nlinarith only [hu,mul_le_mul_of_nonneg_left had (sq_nonneg Y)]
      exact gain_high_of_regular_cap cost Y a hY ha0 (ha.trans (by norm_num)) hlow ht
    by_cases hhalf : Y ≤ 1/2
    · exact gain_high_of_small_mass cost Y a d hY hhalf ha hd hu
    by_cases h4 : 4/7 ≤ Y
    · apply regular
      intro v
      apply (hload v).trans
      apply (div_le_iff₀ hYp).mpr
      linarith only [hg3,h4]
    by_cases hk4 : 4 ≤ k
    · have hg4 : discount k ≤ 4/13 :=
        (gain_discount_card_le (by decide : 1 ≤ 4) hk4).trans (by norm_num [discount,rankFactor])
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
      exact gain_high_of_intermediate_three cost Y a d hY (le_of_not_ge h4) ha hd8 hu
  · letI : IsEmpty E := ⟨fun e => hE ⟨e⟩⟩
    norm_num [gainReservedCliqueCost,gainInternalReserve,cliqueCost,internalCost]


/-- The first mixed-clique case in Section 5. If every edge covers at
least two of a common three points, the overlap loss pays the full cost. -/
theorem gain_triangle_reserved_clique_cost (edges : E → Finset V) (x : E → ℝ) (tri : Finset V)
    (htri : tri.card = 3) (hcover : ∀ e, 2 ≤ (edges e ∩ tri).card)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    gainReservedCliqueCost edges x ≤ (1-(∑ e, edgeMass edges x e))/3 := by
  let y := edgeMass edges x
  let Y := ∑ e, y e
  let ℓ := pointMass edges y
  have hmin (e : E) : 2 ≤ (edges e).card :=
    (hcover e).trans (Finset.card_le_card Finset.inter_subset_left)
  have hne (e : E) : (edges e).Nonempty :=
    Finset.card_pos.mp (by have h := hmin e; omega)
  have hy (e : E) : 0 ≤ y e :=
    mul_nonneg (gain_discount_card_nonneg (by have h := hmin e; omega)) (hx.1 e)
  have hY : 0 ≤ Y := Finset.sum_nonneg (fun e _ => hy e)
  have hlow := gain_clique_cost_lower edges x hne hx hcl
  have hup := gain_clique_cost_upper edges x 2 (by decide) hmin hx hcl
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
  have hc : gainReservedCliqueCost edges x ≤ (1/3)*Y*(1-Y) := by
    change gainReservedCliqueCost edges x ≤ gain_surcharge 2*Y+Y^2-Moments edges y at hup
    norm_num [gain_surcharge] at hup
    nlinarith only [hup, hsch, hp, hsq]
  exact gain_high_of_regular_cap _ Y (1/3) hY (by norm_num) le_rfl hlow hc

#print axioms gain_high_reserved_clique_cost
#print axioms gain_triangle_reserved_clique_cost
end
end FKS
