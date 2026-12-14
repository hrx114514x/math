import Suite.FranklS31TailRowEndpoint
import Suite.FranklS31RowOneLeftTail
import Suite.FranklS31SevenSingletonNative
import Suite.FranklS31FittedBandBranch

namespace FranklS31ActualSmallTail
open Set Real
open FranklS31Directed FranklS31SevenSingleton FranklS31TailNumerics
open FranklS31InsideFittedBand (tauE etaE kE siteE fixedE centerQ βE mass_eval singleton_matches)
open FranklS31AllOriginalRankDebits FranklS31OriginalDebitDifference
open FranklS31FeatureGram FranklS31SmallRateTail
open FranklS31TightRowOne (E C m z hdelta charge mul_real rat_real)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 1400000

private theorem left_zeroEnv (i : ℕ) : (Box.point 0).Holds (tailEnv 0 i) := by
  cases i <;> simpa only [Rat.cast_zero] using holds_point (0:ℚ)

private theorem left_check_constant_lo (e : E) (r : ℚ)
    (ok : (e.intervalFast (fun _=>Box.point 0)).1=true ∧
      r≤(e.intervalFast (fun _=>Box.point 0)).2.lo) : (r:ℝ)≤constR e :=
  (Rat.cast_le.mpr ok.2).trans (intervalFast_sound e _ _ left_zeroEnv ok.1).1

private theorem left_massm : constR m=(0.6112:ℝ) := by norm_num [constR,m,C,Expr.real]
private theorem left_trow : constR (tauE 0)=(0.6465265:ℝ) := by
  have E : (stripe (0:Fin 7)).tau=(0.6465265:ℚ) := by rfl
  rw [tauE,E]
  norm_num [constR,C,Expr.real]
private theorem left_erow : constR (etaE 0)=(0.0099858:ℝ) := by
  have E : (stripe (0:Fin 7)).eta=(0.0099858:ℚ) := by rfl
  rw [etaE,E]
  norm_num [constR,C,Expr.real]
private theorem left_xcutrow : (xCut (0:Fin 7):ℝ)=(0.000156028125:ℝ) := by
  have E : xCut (0:Fin 7)=(0.000156028125:ℚ) := by
    have H : (stripe (0:Fin 7)).eta=(0.0099858:ℚ) := rfl
    norm_num [xCut,H,min_def]
  rw [E]
  norm_num
private theorem left_constDeltaNonneg : 0≤constR hdelta := by
  simpa only [Rat.cast_zero] using left_check_constant_lo hdelta 0 (by native_decide)
private theorem left_charge_eq : constR charge=(0.09:ℝ)*constR hdelta := by
  unfold charge constR
  rw [mul_real,rat_real]
  norm_num
private theorem left_x_cut_pos : (xCut (0:Fin 7):ℝ)∈Ioc (0:ℝ) 1 := by
  rw [left_xcutrow]; constructor <;> norm_num

private theorem left_actual_y_sites_equal_at_gap_zero {y : ℝ} (hy : (0.85248:ℝ)≤y)
    (h : branchR 0 y=0) : siteR 0 true y=siteR 0 false y := by
  have yp : 0<y := by linarith
  have ve := branchR_exact (0:Fin 7) y
  rw [h] at ve
  let d := A0 (y*y)-constR (kE (0:Fin 7))
  have dEq : d*y^2=(constR m*constR (tauE 0))^2 := by
    have E : A0 (y*y)*(y*y)=binEntropy (y*y) := by
      unfold A0
      rw [FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
      exact div_mul_cancel₀ _ (mul_ne_zero yp.ne' yp.ne')
    unfold d
    rw [pow_two y,sub_mul,E]
    linarith only [ve]
  have H := common_branches_match_on_interface (m:=constR m) (τ:=constR (tauE 0))
    (δ:=constR hdelta) (t:=sqrt ((constR m*constR (tauE 0))^2-constR charge))
    (y:=y) (d:=d) (by rw [left_massm]; norm_num) (by rw [left_trow]; norm_num) left_constDeltaNonneg
    (sqrt_nonneg _) (by linarith) dEq
  rw [siteR_exact,siteR_exact,commonR_exact,commonR_exact]
  simp only [if_pos rfl,if_neg Bool.false_ne_true,if_true]
  rw [←left_charge_eq] at H
  rw [H]

/-- Full source net of the original exact rank debit on the first
row true small-x, left q edge, including y=1 and the branch interface. -/
theorem actual_row1_left_small_rate_tail_net {x y : ℝ}
    (hx : x∈Ioc (0:ℝ) (xCut (0:Fin 7):ℝ))
    (hy : y∈Icc (0.85248:ℝ) 1) :
    -((stripe (0:Fin 7)).debitAllowance:ℝ)≤actualPair (0:Fin 7) 0.85248 x y-
      exactDebit ((originalSeven (0:Fin 7)).κ:ℝ) := by
  have hqr : (qRat false:ℝ)=(0.85248:ℝ) := by norm_num [qRat]
  have xI : x∈Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.trans left_x_cut_pos.2⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85248).trans_le hy.1,hy.2⟩
  have qI : (qRat false:ℝ)∈Ioc (0:ℝ) 1 := by rw [hqr]; constructor <;> norm_num
  have hor : x≤(qRat false:ℝ) ∧ (qRat false:ℝ)≤y ∧ (xCut (0:Fin 7):ℝ)<y := by
    rw [hqr]
    exact ⟨hx.2.trans (by rw [left_xcutrow]; norm_num),hy.1,
      (by rw [left_xcutrow]; norm_num : (xCut (0:Fin 7):ℝ)<0.85248).trans_le hy.1⟩
  have h := FranklS31ClosedHighTail.actual_row1_left_tail_closed hy
  change (0<branchR 0 y→(goal 0:ℝ)≤_) ∧ (branchR 0 y<0→(goal 0:ℝ)≤_) ∧
    (branchR 0 y=0→(goal 0:ℝ)≤_ ∨ (goal 0:ℝ)≤_) at h
  have pay (b : Bool) (hb : siteR 0 b y=actualSite 0 y)
      (hg : (goal 0:ℝ)≤(tailExpr 0 false b (.coord 0)).real (tailEnv y)) :
      (goal 0:ℝ)≤actualPair 0 0.85248 x y := by
    rw [formulaR_exact] at hg
    have B := formulaR_le_actualPair_of_site_lower 0 false b xI yI left_x_cut_pos hx.2 qI hor
      (by rw [left_erow]; norm_num) (by rw [left_massm]; norm_num) (actual_small_site_lower hx) hb
    rw [hqr] at B
    exact hg.trans B
  have main : (goal 0:ℝ)≤actualPair 0 0.85248 x y := by
    rcases lt_trichotomy (branchR 0 y) 0 with hn|hz|hp
    · exact pay false (by simp [actualSite,not_le.mpr hn]) (h.2.1 hn)
    · have eq := left_actual_y_sites_equal_at_gap_zero hy.1 hz
      rcases h.2.2 hz with ht|hf
      · exact pay true (by simp [actualSite,hz]) ht
      · exact pay false (by simp [actualSite,hz,eq]) hf
    · exact pay true (by simp [actualSite,hp.le]) (h.1 hp)
  unfold goal at main
  rw [Rat.cast_sub] at main
  linarith only [main,exact_seven_debit_upper 0]


private theorem actual_site_in_fitted_stripe {v : ℝ} (hv : v∈Icc (0.85248:ℝ) 0.8556) :
    actualSite (0:Fin 7) v =
      (siteE (0:Fin 7) (.coord 0)).real (FranklS31SevenSingleton.env v) := by
  have hp : 0<branchR (0:Fin 7) v := by
    change 0<(FranklS31DiagonalPairs.branchGap (0:Fin 7) (.coord 0)).real (tailEnv v)
    rw [FranklS31FittedBandBranch.branch_eq_gap]
    exact FranklS31FittedBandBranch.true_band_j_uses_free_branch 0 hv
  rw [actualSite,if_pos hp.le]
  rfl

/-- The verified left and right small-rate certificates, together with
the original singleton on the part where y truncates the fitted stripe,
give every admissible q in the closed stripe. -/
theorem actual_row1_full_fitted_small_rate_tail_net {x y q : ℝ}
    (hx : x∈Ioc (0:ℝ) (xCut (0:Fin 7):ℝ))
    (hy : y∈Icc (0.85248:ℝ) 1)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (hqy : q≤y) :
    -((stripe (0:Fin 7)).debitAllowance:ℝ)≤actualPair 0 q x y-
      exactDebit ((originalSeven (0:Fin 7)).κ:ℝ) := by
  let debit := exactDebit ((originalSeven (0:Fin 7)).κ:ℝ)
  let allowance : ℝ := (stripe (0:Fin 7)).debitAllowance
  let Z := constR z
  have hz : 0<Z := by
    change 0<z.real (tailEnv 0)
    rw [mass_eval]
    norm_num
  let L := (debit-allowance)/Z
  have xI : x∈Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.trans left_x_cut_pos.2⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85248).trans_le hy.1,hy.2⟩
  have cutlt : (xCut (0:Fin 7):ℝ)<0.85248 := by rw [left_xcutrow]; norm_num
  have xql : x<0.85248 := hx.2.trans_lt cutlt
  have hxy : x<y := xql.trans_le hy.1
  have qI : q∈Icc x y := ⟨xql.le.trans hq.1,hqy⟩
  have floor_bound (r : ℝ)
      (hr : -allowance≤actualPair 0 r x y-debit) :
      L≤FranklS31TwoRateWeight.rowPair x y (constR (fixedE 0)) (constR βE)
        (actualSite 0 x) (actualSite 0 y) (centerQ 0) (stripe 0).ξ r := by
    apply (div_le_iff₀ hz).2
    change -allowance≤Z*FranklS31TwoRateWeight.rowPair x y (constR (fixedE 0)) (constR βE)
        (actualSite 0 x) (actualSite 0 y) (centerQ 0) (stripe 0).ξ r-debit at hr
    linarith only [hr]
  have H := FranklS31TwoRateWeight.pair_stripe_endpoint_or_singleton
    (a:=constR (fixedE 0)) (β:=constR βE) (sx:=actualSite 0 x) (sy:=actualSite 0 y)
    (fc:=(centerQ 0:ℝ)) (ξ:=((stripe 0).ξ:ℝ)) (L:=L)
    xI yI hxy (by constructor <;> norm_num) (by constructor <;> norm_num) hq qI
    (fun _=>floor_bound 0.85248 (actual_row1_left_small_rate_tail_net hx hy))
    (fun hp=>floor_bound 0.8556 (actual_row1_right_small_rate_tail_net hx ⟨hp.2,hy.2⟩))
    (fun hxFit=>(not_lt_of_ge hxFit.1 xql).elim)
    (by
      intro hyFit
      rw [actual_site_in_fitted_stripe hyFit]
      apply (div_le_iff₀ hz).2
      have hs := all_seven_original_singleton_net (0:Fin 7) hyFit
      rw [singleton_matches] at hs
      change -allowance≤(0.6112:ℝ)^2*FranklS31TwoRateWeight.rowSingleton y (constR (fixedE 0))
        (constR βE) ((siteE (0:Fin 7) (.coord 0)).real (FranklS31SevenSingleton.env y))
        (centerQ 0) (stripe 0).ξ-debit at hs
      have ez : Z=(0.6112:ℝ)^2 := mass_eval (tailEnv 0)
      rw [ez]
      linarith only [hs])
  have H' := (div_le_iff₀ hz).1 H
  change -allowance≤Z*FranklS31TwoRateWeight.rowPair x y (constR (fixedE 0)) (constR βE)
    (actualSite 0 x) (actualSite 0 y) (centerQ 0) (stripe 0).ξ q-debit
  linarith only [H']


end
end FranklS31ActualSmallTail
#print axioms FranklS31ActualSmallTail.actual_row1_left_small_rate_tail_net
#print axioms FranklS31ActualSmallTail.actual_row1_full_fitted_small_rate_tail_net
