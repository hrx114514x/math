import Suite.FKSStarResidual
import Suite.FKSStarCost

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
variable {E : Type} [DecidableEq E]

/-- The exact square-sum decomposition for the individual leaf variance. -/
theorem leaf_variance_decompose (s : Finset E) (y : E → ℝ) (hs : s.Nonempty) :
    let t : ℝ := s.card
    let u := ∑ e ∈ s, y e
    ∑ e ∈ s, (y e)^2 = u^2/t + ∑ e ∈ s, (y e-u/t)^2 := by
  dsimp only
  let t : ℝ := s.card
  let u := ∑ e ∈ s, y e
  let m := u/t
  have htp : 0 < t := by
    change (0:ℝ) < ((s.card:ℕ):ℝ)
    exact_mod_cast Finset.card_pos.mpr hs
  have ht : t ≠ 0 := ne_of_gt htp
  have hm : t*m = u := by rw [mul_comm]; exact div_mul_cancel₀ u ht
  have Hw : ∑ e ∈ s, (y e-m)^2 = (∑ e ∈ s, (y e)^2)-2*m*u+t*m^2 := by
    have H (e : E) : (y e-m)^2 = (y e)^2-2*m*y e+m^2 := by ring
    simp_rw [H,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
    simp [u,t,nsmul_eq_mul]
  change _ = u^2/t + ∑ e ∈ s, (y e-m)^2
  rw [Hw]
  have hp : u^2/t = m*u := by unfold m; ring
  rw [hp]
  nlinarith only [congrArg (fun x : ℝ => x*m) hm]

/-- Cauchy--Schwarz after centering the indicator of the covered subset.
Unlike a simple maximum-leaf bound this keeps the actual leaf variance.
This is the geometric input to the manuscript's formula (rq). -/
theorem covered_subset_variance_bound (s q : Finset E) (y : E → ℝ)
    (hs : s.Nonempty) (hq : q ⊆ s) :
    let t : ℝ := s.card
    let k : ℝ := q.card
    let u := ∑ e ∈ s, y e
    let V₀ := ∑ e ∈ s, (y e-u/t)^2
    (∑ e ∈ q, y e) ≤ (k/t)*u + Real.sqrt V₀ * Real.sqrt (k*(t-k)/t) := by
  classical
  dsimp only
  let t : ℝ := s.card
  let k : ℝ := q.card
  let u := ∑ e ∈ s, y e
  let f (e : E) := y e-u/t
  let I (e : E) : ℝ := if e ∈ q then 1 else 0
  let g (e : E) := I e-k/t
  let V₀ := ∑ e ∈ s, (f e)^2
  have htp : 0 < t := by
    change (0:ℝ) < ((s.card:ℕ):ℝ)
    exact_mod_cast Finset.card_pos.mpr hs
  have ht : t ≠ 0 := ne_of_gt htp
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hkt : k ≤ t := by
    change (q.card:ℝ) ≤ (s.card:ℝ)
    exact_mod_cast Finset.card_le_card hq
  have hI : (∑ e ∈ s, I e) = k := by
    unfold I
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hq]
    simp [k]
  have hf : (∑ e ∈ s, f e) = 0 := by
    unfold f
    rw [Finset.sum_sub_distrib]
    have H : (∑ _e ∈ s, u/t) = t*(u/t) := by simp [t,nsmul_eq_mul]
    rw [H, mul_comm, div_mul_cancel₀ _ ht]
    change u-u=0
    ring
  have hqf : (∑ e ∈ q, f e) = (∑ e ∈ q, y e)-k*(u/t) := by
    unfold f
    rw [Finset.sum_sub_distrib]
    simp [k,nsmul_eq_mul]
  have hd : (∑ e ∈ s, f e*g e) = ∑ e ∈ q, f e := by
    unfold g
    have h (e : E) : f e * (I e-k/t) = (if e ∈ q then f e else 0) - (k/t)*f e := by
      by_cases he : e ∈ q <;> simp [I,he] <;> ring
    simp_rw [h,Finset.sum_sub_distrib,←Finset.sum_filter,←Finset.mul_sum,
      Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hq,hf]
    ring
  have hN : (∑ e ∈ s, (g e)^2) = k*(t-k)/t := by
    have H (e : E) : (g e)^2 = I e-2*(k/t)*I e+(k/t)^2 := by
      by_cases he : e ∈ q <;> simp [g,I,he] <;> ring
    simp_rw [H,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hI]
    have H : (∑ _e ∈ s, (k/t)^2) = t*(k/t)^2 := by simp [t,nsmul_eq_mul]
    rw [H]
    field_simp [ht]
    <;> ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s f g
  rw [hd,hN,hqf] at hCS
  change ((∑ e ∈ q, y e)-k*(u/t))^2 ≤ V₀*(k*(t-k)/t) at hCS
  have hV : 0 ≤ V₀ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hK : 0 ≤ k*(t-k)/t := div_nonneg (mul_nonneg hk (sub_nonneg.mpr hkt)) htp.le
  have h0 : 0 ≤ Real.sqrt V₀*Real.sqrt (k*(t-k)/t) := by positivity
  have hR : (Real.sqrt V₀*Real.sqrt (k*(t-k)/t))^2 = V₀*(k*(t-k)/t) := by
    rw [mul_pow,Real.sq_sqrt hV,Real.sq_sqrt hK]
  have H : (∑ e ∈ q, y e)-k*(u/t) ≤ Real.sqrt V₀*Real.sqrt (k*(t-k)/t) := by
    by_contra! HH
    have Hs := (sq_lt_sq₀ h0 (h0.trans HH.le)).mpr HH
    rw [hR] at Hs
    linarith only [Hs,hCS]
  change (∑ e ∈ q,y e) ≤ (k/t)*u+Real.sqrt V₀*Real.sqrt (k*(t-k)/t)
  have Hord : k*(u/t) = (k/t)*u := by ring
  linarith only [H,Hord]

/-- Discharge all rank-credit hypotheses of the q-bound from the actual
leaf weights and covering ranks. The already-proved raw variance envelope
is the only remaining cost hypothesis of this wrapper. -/
theorem covered_rank_q_residual (s : Finset E) (y : E → ℝ) (rank : E → ℕ) (B : ℝ)
    (hs : s.Nonempty) (hy : ∀ e ∈ s, 0 ≤ y e) (hr : ∀ e ∈ s, 2 ≤ rank e)
    (hu : (∑ e ∈ s, y e) ≤ 2/3)
    (hB : let t : ℝ := s.card
          let u := ∑ e ∈ s, y e
          let V₀ := ∑ e ∈ s, (y e-u/t)^2
          B ≤ (t-4)/(3*t)-(64/245)*(2/3-u)-3*V₀) :
    let t : ℝ := s.card
    let q : ℝ := (s.filter (fun e => rank e = 2)).card
    B-(∑ e ∈ s, rankCredit (rank e)*y e) ≤
      max 0 ((t-4)/(3*t)-2*(25/126)*(t-q)/(3*t)+(25/126)^2*q*(t-q)/(12*t)) := by
  dsimp only
  let low := s.filter (fun e => rank e = 2)
  let t : ℝ := s.card
  let q : ℝ := low.card
  let u := ∑ e ∈ s, y e
  let V₀ := ∑ e ∈ s, (y e-u/t)^2
  let D := ∑ e ∈ s, rankCredit (rank e)*y e
  let r := (t-4)/(3*t)
  let K : ℝ := 25/126
  have htp : 0 < t := by
    change (0:ℝ) < (s.card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hs
  have hk : 0 ≤ q := Nat.cast_nonneg _
  have hqt : q ≤ t := by
    change (low.card:ℝ) ≤ (s.card:ℝ)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun e => rank e = 2) s)
  have hVp : 0 ≤ V₀ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hNK : 0 ≤ q*(t-q)/t := div_nonneg (mul_nonneg hk (sub_nonneg.mpr hqt)) htp.le
  have hnon (e : E) (he : e ∈ s) : 0 ≤ rankCredit (rank e) :=
    rankCredit_nonneg ((by decide : 1 ≤ 2).trans (hr e he))
  have hD : K*(u-(∑ e ∈ low, y e)) ≤ D := by
    have H := Finset.sum_filter_add_sum_filter_not (s := s) (p := fun e => rank e = 2) (f := y)
    have Hdiff : u-(∑ e ∈ low, y e) = ∑ e ∈ s.filter (fun e => rank e ≠ 2), y e := by
      change (∑ e ∈ low,y e)+_ = u at H
      linarith only [H]
    rw [Hdiff,Finset.mul_sum]
    calc
      _ ≤ ∑ e ∈ s.filter (fun e => rank e ≠ 2), rankCredit (rank e)*y e := by
        apply Finset.sum_le_sum
        intro e he
        have hs' := (Finset.mem_filter.mp he).1
        have h3 : 3 ≤ rank e := by
          have h2 := hr e hs'
          have hn := (Finset.mem_filter.mp he).2
          omega
        have Hk : K ≤ rankCredit (rank e) := by
          change (25:ℝ)/126 ≤ rankCredit (rank e)
          rw [← rankCredit_values.2.1]
          exact min_le_min le_rfl (rankExcess_two_mono (by decide : 2 ≤ 3) h3)
        exact mul_le_mul_of_nonneg_right Hk (hy e hs')
      _ ≤ D := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun e he _ => mul_nonneg (hnon e he) (hy e he))
  have Hmass := covered_subset_variance_bound s low y hs (Finset.filter_subset _ _)
  change (∑ e ∈ low,y e) ≤ (q/t)*u+Real.sqrt V₀*Real.sqrt (q*(t-q)/t) at Hmass
  have Hcredit : K*((1-q/t)*u-Real.sqrt V₀*Real.sqrt (q*(t-q)/t)) ≤ D := by
    have H : (1-q/t)*u-Real.sqrt V₀*Real.sqrt (q*(t-q)/t) ≤
        u-(∑ e ∈ low, y e) := by
      calc
        _ = u-((q/t)*u+Real.sqrt V₀*Real.sqrt (q*(t-q)/t)) := by ring
        _ ≤ _ := sub_le_sub_left Hmass u
    exact (mul_le_mul_of_nonneg_left H (show 0 ≤ K by norm_num [K])).trans hD
  change B ≤ r-(64/245)*(2/3-u)-3*V₀ at hB
  have HB := star_residual_q u B r D V₀ (Real.sqrt (q*(t-q)/t)) (q/t) hu
    (div_nonneg hk htp.le) hVp hB Hcredit
  rw [Real.sq_sqrt hNK] at HB
  have hcalc : r-(2/3)*(25/126)*(1-q/t)+(25/126)^2*(q*(t-q)/t)/12 =
      r-2*(25/126)*(t-q)/(3*t)+(25/126)^2*q*(t-q)/(12*t) := by
    field_simp [ne_of_gt htp]
    <;> ring
  rw [hcalc] at HB
  exact HB.trans (le_max_right _ _)

#print axioms covered_rank_q_residual

#print axioms leaf_variance_decompose
#print axioms covered_subset_variance_bound
end
end FKS
