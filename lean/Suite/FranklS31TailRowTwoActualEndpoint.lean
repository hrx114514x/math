import Suite.FranklS31TailRowOneLeftEndpoint
import Suite.FranklS31RowTwoLeftTail
import Suite.FranklS31RowTwoRightTail
import Suite.FranklS31SevenSingletonNative
import Suite.FranklS31FittedBandBranch

namespace FranklS31ActualSmallTail
open Set Real
open FranklS31Directed FranklS31SevenSingleton FranklS31TailNumerics
open FranklS31InsideFittedBand (tauE etaE kE siteE fixedE centerQ βE mass_eval singleton_matches)
open FranklS31AllOriginalRankDebits FranklS31OriginalDebitDifference
open FranklS31FeatureGram FranklS31SmallRateTail
open FranklS31ActualFeatureSeries (rateFeature pen)
open FranklS31TightRowOne (E C sq a0 m M z energy hdelta charge feat P
  add_real sub_real mul_real div_real neg_real one_real two_real zero_real rat_real)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 1400000

private theorem rowTwo_zeroEnv (i : ℕ) : (Box.point 0).Holds (tailEnv 0 i) := by
  cases i <;> simpa only [Rat.cast_zero] using holds_point (0:ℚ)

private theorem rowTwo_check_constant_lo (e : E) (r : ℚ)
    (ok : (e.intervalFast (fun _=>Box.point 0)).1=true ∧
      r≤(e.intervalFast (fun _=>Box.point 0)).2.lo) : (r:ℝ)≤constR e :=
  (Rat.cast_le.mpr ok.2).trans (intervalFast_sound e _ _ rowTwo_zeroEnv ok.1).1

private theorem rowTwo_check_constant_hi (e : E) (r : ℚ)
    (ok : (e.intervalFast (fun _=>Box.point 0)).1=true ∧
      (e.intervalFast (fun _=>Box.point 0)).2.hi≤r) : constR e≤(r:ℝ) :=
  (intervalFast_sound e _ _ rowTwo_zeroEnv ok.1).2.trans (Rat.cast_le.mpr ok.2)

private theorem rowTwo_massm : constR m=(0.6112:ℝ) := by norm_num [constR,m,C,Expr.real]
private theorem rowTwo_energ : constR energy=(2.12392:ℝ) := by norm_num [constR,energy,C,Expr.real]
private theorem rowTwo_trow : constR (tauE 1)=(0.6613581:ℝ) := by
  have E : (stripe (1:Fin 7)).tau=(0.6613581:ℚ) := by rfl
  rw [tauE,E]
  norm_num [constR,C,Expr.real]
private theorem rowTwo_erow : constR (etaE 1)=(0.0319938:ℝ) := by
  have E : (stripe (1:Fin 7)).eta=(0.0319938:ℚ) := by rfl
  rw [etaE,E]
  norm_num [constR,C,Expr.real]
private theorem rowTwo_xcutrow : (xCut (1:Fin 7):ℝ)=(0.000499903125:ℝ) := by
  have E : xCut (1:Fin 7)=(0.000499903125:ℚ) := by
    have H : (stripe (1:Fin 7)).eta=(0.0319938:ℚ) := rfl
    norm_num [xCut,H,min_def]
  rw [E]
  norm_num
private theorem rowTwo_constMnonneg : 0≤constR M := by
  simpa only [Rat.cast_zero] using rowTwo_check_constant_lo M 0 (by native_decide)
private theorem rowTwo_constDeltaNonneg : 0≤constR hdelta := by
  simpa only [Rat.cast_zero] using rowTwo_check_constant_lo hdelta 0 (by native_decide)
private theorem rowTwo_constKle1 : constR (kE 1)≤1 := by
  simpa only [Rat.cast_one] using rowTwo_check_constant_hi (kE 1) 1 (by native_decide)
private theorem rowTwo_charge_eq : constR charge=(0.09:ℝ)*constR hdelta := by
  unfold charge constR
  rw [mul_real,rat_real]
  norm_num
private theorem rowTwo_constRadNonneg : 0≤(constR m*constR (tauE 1))^2-constR charge := by
  have H := rowTwo_check_constant_lo (sq (m*tauE (1:Fin 7))-charge) 0 (by native_decide)
  change ((0:ℚ):ℝ)≤(constR m*constR (tauE 1))*(constR m*constR (tauE 1))-constR charge at H
  simpa only [Rat.cast_zero,pow_two] using H

private theorem rowTwo_x_cut_pos : (xCut (1:Fin 7):ℝ)∈Ioc (0:ℝ) 1 := by
  rw [rowTwo_xcutrow]; constructor <;> norm_num

private theorem rowTwo_both_small_common_nonnegative (b : Bool) {x : ℝ}
    (hx : x∈Ioc (0:ℝ) (xCut (1:Fin 7):ℝ)) : 0≤commonR 1 b x := by
  let d := A0 (x*x)-constR (kE (1:Fin 7))
  let v := constR m*constR (tauE (1:Fin 7))
  let t := sqrt (v^2-constR charge)
  have vpos : 0<v := by unfold v; rw [rowTwo_massm,rowTwo_trow]; norm_num
  cases b
  · rw [commonR_exact]
    simp only [if_neg Bool.false_ne_true]
    apply high_common_nonneg_small hx.1 (by rw [rowTwo_massm]; norm_num)
    · have bx : x^2≤(0.000499903125:ℝ)^2 := pow_le_pow_left₀ hx.1.le (by simpa only [rowTwo_xcutrow] using hx.2) 2
      have hk := mul_le_mul_of_nonneg_right rowTwo_constKle1 (sq_nonneg x)
      rw [rowTwo_massm,rowTwo_trow]
      nlinarith only [bx,hk]
    · apply A0_nonneg
      exact ⟨mul_pos hx.1 hx.1,(mul_le_of_le_one_right hx.1.le (hx.2.trans rowTwo_x_cut_pos.2)).trans
        (hx.2.trans rowTwo_x_cut_pos.2)⟩
  · rw [commonR_exact]
    simp only [if_pos rfl]
    have H : constR charge=v^2-t^2 := by
      have X : t^2=v^2-constR charge := sq_sqrt rowTwo_constRadNonneg
      linarith
    exact free_common_nonnegative (by rw [rowTwo_massm]; norm_num) (by rw [rowTwo_trow]; norm_num)
      rowTwo_constDeltaNonneg (sqrt_nonneg _) (sqrt_nonneg _)
      (add_pos_of_pos_of_nonneg vpos (sqrt_nonneg _)) H

theorem rowTwo_actual_small_site_lower {x : ℝ} (hx : x∈Ioc (0:ℝ) (xCut (1:Fin 7):ℝ)) :
    lR 1+constR (etaE 1*m)/x≤actualSite 1 x := by
  have xI : x∈Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.trans rowTwo_x_cut_pos.2⟩
  have xx : x*x∈Ioc (0:ℝ) 1 := ⟨mul_pos hx.1 hx.1,
    (mul_le_of_le_one_right hx.1.le xI.2).trans xI.2⟩
  have cc : (xCut (1:Fin 7):ℝ)*(xCut (1:Fin 7):ℝ)∈Ioc (0:ℝ) 1 :=
    ⟨mul_pos rowTwo_x_cut_pos.1 rowTwo_x_cut_pos.1,
      (mul_le_of_le_one_right rowTwo_x_cut_pos.1.le rowTwo_x_cut_pos.2).trans rowTwo_x_cut_pos.2⟩
  have hp := penalty_mono xx cc (mul_self_le_mul_self hx.1.le hx.2)
  have hv := mul_le_mul_of_nonneg_left (V_le_one xI) (mul_nonneg (by norm_num : (0:ℝ)≤2) rowTwo_constMnonneg)
  rw [lR_exact]
  have H (b : Bool) : -2*constR M-pen ((xCut (1:Fin 7):ℝ)*(xCut (1:Fin 7):ℝ))+
      constR (etaE 1*m)/x≤siteR 1 b x := by
    rw [siteR_exact]
    have hv' : 0≤constR energy*commonR 1 b x :=
      mul_nonneg (by rw [rowTwo_energ]; norm_num) (rowTwo_both_small_common_nonnegative b hx)
    linarith only [hp,hv,hv']
  unfold actualSite
  split_ifs <;> exact H _

private theorem rowTwo_actual_y_sites_equal_at_gap_zero {y : ℝ} (hy : (0.85248:ℝ)≤y)
    (h : branchR 1 y=0) : siteR 1 true y=siteR 1 false y := by
  have yp : 0<y := by linarith
  have ve := branchR_exact (1:Fin 7) y
  rw [h] at ve
  let d := A0 (y*y)-constR (kE (1:Fin 7))
  have dEq : d*y^2=(constR m*constR (tauE 1))^2 := by
    have E : A0 (y*y)*(y*y)=binEntropy (y*y) := by
      unfold A0
      rw [FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
      exact div_mul_cancel₀ _ (mul_ne_zero yp.ne' yp.ne')
    unfold d
    rw [pow_two y,sub_mul,E]
    linarith only [ve]
  have H := common_branches_match_on_interface (m:=constR m) (τ:=constR (tauE 1))
    (δ:=constR hdelta) (t:=sqrt ((constR m*constR (tauE 1))^2-constR charge))
    (y:=y) (d:=d) (by rw [rowTwo_massm]; norm_num) (by rw [rowTwo_trow]; norm_num) rowTwo_constDeltaNonneg
    (sqrt_nonneg _) (by linarith) dEq
  rw [siteR_exact,siteR_exact,commonR_exact,commonR_exact]
  simp only [if_pos rfl,if_neg Bool.false_ne_true,if_true]
  rw [←rowTwo_charge_eq] at H
  rw [H]

theorem actual_row2_endpoint_small_rate_tail_net (right : Bool) {x y : ℝ}
    (hx : x∈Ioc (0:ℝ) (xCut (1:Fin 7):ℝ))
    (hy : y∈Icc (qRat right:ℝ) 1) :
    -((stripe (1:Fin 7)).debitAllowance:ℝ)≤actualPair (1:Fin 7) (qRat right:ℝ) x y-
      exactDebit ((originalSeven (1:Fin 7)).κ:ℝ) := by
  have xI : x∈Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.trans rowTwo_x_cut_pos.2⟩
  have qlo : (0.85248:ℝ)≤(qRat right:ℝ) := by cases right <;> norm_num [qRat]
  have qI : (qRat right:ℝ)∈Ioc (0:ℝ) 1 := by cases right <;> constructor <;> norm_num [qRat]
  have yI : y∈Ioc (0:ℝ) 1 := ⟨qI.1.trans_le hy.1,hy.2⟩
  have cutlt : (xCut (1:Fin 7):ℝ)<(qRat right:ℝ) := by rw [rowTwo_xcutrow]; cases right <;> norm_num [qRat]
  have hor : x≤(qRat right:ℝ) ∧ (qRat right:ℝ)≤y ∧ (xCut (1:Fin 7):ℝ)<y :=
    ⟨hx.2.trans cutlt.le,hy.1,cutlt.trans_le hy.1⟩
  have h : (0<branchR 1 y→(goal 1:ℝ)≤(tailExpr 1 right true (.coord 0)).real (tailEnv y)) ∧
      (branchR 1 y<0→(goal 1:ℝ)≤(tailExpr 1 right false (.coord 0)).real (tailEnv y)) ∧
      (branchR 1 y=0→(goal 1:ℝ)≤(tailExpr 1 right true (.coord 0)).real (tailEnv y) ∨
        (goal 1:ℝ)≤(tailExpr 1 right false (.coord 0)).real (tailEnv y)) := by
    cases right
    · apply actual_row2_left_tail_closed
      norm_num [qRat] at hy ⊢
      exact hy
    · apply actual_row2_right_tail_closed
      norm_num [qRat] at hy ⊢
      exact hy
  have pay (b : Bool) (hb : siteR 1 b y=actualSite 1 y)
      (hg : (goal 1:ℝ)≤(tailExpr 1 right b (.coord 0)).real (tailEnv y)) :
      (goal 1:ℝ)≤actualPair 1 (qRat right:ℝ) x y := by
    rw [formulaR_exact] at hg
    have B := formulaR_le_actualPair_of_site_lower 1 right b xI yI rowTwo_x_cut_pos hx.2 qI hor
      (by rw [rowTwo_erow]; norm_num) (by rw [rowTwo_massm]; norm_num) (rowTwo_actual_small_site_lower hx) hb
    exact hg.trans B
  have main : (goal 1:ℝ)≤actualPair 1 (qRat right:ℝ) x y := by
    rcases lt_trichotomy (branchR 1 y) 0 with hn|hz|hp
    · exact pay false (by simp [actualSite,not_le.mpr hn]) (h.2.1 hn)
    · have eq := rowTwo_actual_y_sites_equal_at_gap_zero (qlo.trans hy.1) hz
      rcases h.2.2 hz with ht|hf
      · exact pay true (by simp [actualSite,hz]) ht
      · exact pay false (by simp [actualSite,hz,eq]) hf
    · exact pay true (by simp [actualSite,hp.le]) (h.1 hp)
  unfold goal at main
  rw [Rat.cast_sub] at main
  linarith only [main,exact_seven_debit_upper 1]


private theorem rowTwo_actual_site_in_fitted_stripe {v : ℝ} (hv : v∈Icc (0.85248:ℝ) 0.8556) :
    actualSite (1:Fin 7) v =
      (siteE (1:Fin 7) (.coord 0)).real (FranklS31SevenSingleton.env v) := by
  have hp : 0<branchR (1:Fin 7) v := by
    change 0<(FranklS31DiagonalPairs.branchGap (1:Fin 7) (.coord 0)).real (tailEnv v)
    rw [FranklS31FittedBandBranch.branch_eq_gap]
    exact FranklS31FittedBandBranch.true_band_j_uses_free_branch 1 hv
  rw [actualSite,if_pos hp.le]
  rfl

/-- The verified left and right small-rate certificates, together with
the original singleton on the part where y truncates the fitted stripe,
give every admissible q in the closed stripe. -/
theorem actual_row2_full_fitted_small_rate_tail_net {x y q : ℝ}
    (hx : x∈Ioc (0:ℝ) (xCut (1:Fin 7):ℝ))
    (hy : y∈Icc (0.85248:ℝ) 1)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (hqy : q≤y) :
    -((stripe (1:Fin 7)).debitAllowance:ℝ)≤actualPair 1 q x y-
      exactDebit ((originalSeven (1:Fin 7)).κ:ℝ) := by
  let debit := exactDebit ((originalSeven (1:Fin 7)).κ:ℝ)
  let allowance : ℝ := (stripe (1:Fin 7)).debitAllowance
  let Z := constR z
  have hz : 0<Z := by
    change 0<z.real (tailEnv 0)
    rw [mass_eval]
    norm_num
  let L := (debit-allowance)/Z
  have xI : x∈Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.trans rowTwo_x_cut_pos.2⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85248).trans_le hy.1,hy.2⟩
  have cutlt : (xCut (1:Fin 7):ℝ)<0.85248 := by rw [rowTwo_xcutrow]; norm_num
  have xql : x<0.85248 := hx.2.trans_lt cutlt
  have hxy : x<y := xql.trans_le hy.1
  have qI : q∈Icc x y := ⟨xql.le.trans hq.1,hqy⟩
  have floor_bound (r : ℝ)
      (hr : -allowance≤actualPair 1 r x y-debit) :
      L≤FranklS31TwoRateWeight.rowPair x y (constR (fixedE 1)) (constR βE)
        (actualSite 1 x) (actualSite 1 y) (centerQ 1) (stripe 1).ξ r := by
    apply (div_le_iff₀ hz).2
    change -allowance≤Z*FranklS31TwoRateWeight.rowPair x y (constR (fixedE 1)) (constR βE)
        (actualSite 1 x) (actualSite 1 y) (centerQ 1) (stripe 1).ξ r-debit at hr
    linarith only [hr]
  have H := FranklS31TwoRateWeight.pair_stripe_endpoint_or_singleton
    (a:=constR (fixedE 1)) (β:=constR βE) (sx:=actualSite 1 x) (sy:=actualSite 1 y)
    (fc:=(centerQ 1:ℝ)) (ξ:=((stripe 1).ξ:ℝ)) (L:=L)
    xI yI hxy (by constructor <;> norm_num) (by constructor <;> norm_num) hq qI
    (fun _=>floor_bound 0.85248 (by
      have h := actual_row2_endpoint_small_rate_tail_net false hx
        (show y∈Icc (qRat false:ℝ) 1 from by simpa [qRat] using hy)
      simpa [qRat] using h))
    (fun hp=>floor_bound 0.8556 (by
      have h := actual_row2_endpoint_small_rate_tail_net true hx
        (show y∈Icc (qRat true:ℝ) 1 from by exact ⟨by simpa [qRat] using hp.2,hy.2⟩)
      simpa [qRat] using h))
    (fun hxFit=>(not_lt_of_ge hxFit.1 xql).elim)
    (by
      intro hyFit
      rw [rowTwo_actual_site_in_fitted_stripe hyFit]
      apply (div_le_iff₀ hz).2
      have hs := all_seven_original_singleton_net (1:Fin 7) hyFit
      rw [singleton_matches] at hs
      change -allowance≤(0.6112:ℝ)^2*FranklS31TwoRateWeight.rowSingleton y (constR (fixedE 1))
        (constR βE) ((siteE (1:Fin 7) (.coord 0)).real (FranklS31SevenSingleton.env y))
        (centerQ 1) (stripe 1).ξ-debit at hs
      have ez : Z=(0.6112:ℝ)^2 := mass_eval (tailEnv 0)
      rw [ez]
      linarith only [hs])
  have H' := (div_le_iff₀ hz).1 H
  change -allowance≤Z*FranklS31TwoRateWeight.rowPair x y (constR (fixedE 1)) (constR βE)
    (actualSite 1 x) (actualSite 1 y) (centerQ 1) (stripe 1).ξ q-debit
  linarith only [H']


end
end FranklS31ActualSmallTail
#print axioms FranklS31ActualSmallTail.rowTwo_actual_small_site_lower
#print axioms FranklS31ActualSmallTail.actual_row2_endpoint_small_rate_tail_net
#print axioms FranklS31ActualSmallTail.actual_row2_full_fitted_small_rate_tail_net
