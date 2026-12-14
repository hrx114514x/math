import Suite.FranklS31TailTransfer

namespace FranklS31ActualSmallTail
open Set Real
open FranklS31Directed FranklS31SevenSingleton FranklS31TailNumerics
open FranklS31InsideFittedBand (tauE etaE kE)
open FranklS31AllOriginalRankDebits FranklS31OriginalDebitDifference
open FranklS31FeatureGram FranklS31SmallRateTail
open FranklS31ActualFeatureSeries (rateFeature pen)
open FranklS31TightRowOne (E C sq a0 m M z energy hdelta charge feat P
  add_real sub_real mul_real div_real neg_real one_real two_real zero_real rat_real)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 1400000

private theorem zeroEnv (i : ℕ) : (Box.point 0).Holds (tailEnv 0 i) := by
  cases i <;> simpa only [Rat.cast_zero] using holds_point (0:ℚ)

private theorem check_constant_lo (e : E) (r : ℚ)
    (ok : (e.intervalFast (fun _=>Box.point 0)).1=true ∧
      r≤(e.intervalFast (fun _=>Box.point 0)).2.lo) : (r:ℝ)≤constR e :=
  (Rat.cast_le.mpr ok.2).trans (intervalFast_sound e _ _ zeroEnv ok.1).1

private theorem check_constant_hi (e : E) (r : ℚ)
    (ok : (e.intervalFast (fun _=>Box.point 0)).1=true ∧
      (e.intervalFast (fun _=>Box.point 0)).2.hi≤r) : constR e≤(r:ℝ) :=
  (intervalFast_sound e _ _ zeroEnv ok.1).2.trans (Rat.cast_le.mpr ok.2)

private theorem massm : constR m=(0.6112:ℝ) := by norm_num [constR,m,C,Expr.real]
private theorem energ : constR energy=(2.12392:ℝ) := by norm_num [constR,energy,C,Expr.real]
private theorem trow : constR (tauE 0)=(0.6465265:ℝ) := by
  have E : (stripe (0:Fin 7)).tau=(0.6465265:ℚ) := by decide +kernel
  rw [tauE,E]
  norm_num [constR,C,Expr.real]
private theorem erow : constR (etaE 0)=(0.0099858:ℝ) := by
  have E : (stripe (0:Fin 7)).eta=(0.0099858:ℚ) := by decide +kernel
  rw [etaE,E]
  norm_num [constR,C,Expr.real]
private theorem xcutrow : (xCut (0:Fin 7):ℝ)=(0.000156028125:ℝ) := by
  have E : xCut (0:Fin 7)=(0.000156028125:ℚ) := by decide +kernel
  rw [E]
  norm_num
private theorem constMnonneg : 0≤constR M := by
  simpa only [Rat.cast_zero] using check_constant_lo M 0 (by native_decide)
private theorem constDeltaNonneg : 0≤constR hdelta := by
  simpa only [Rat.cast_zero] using check_constant_lo hdelta 0 (by native_decide)
private theorem constKle1 : constR (kE 0)≤1 := by
  simpa only [Rat.cast_one] using check_constant_hi (kE 0) 1 (by native_decide)
private theorem charge_eq : constR charge=(0.09:ℝ)*constR hdelta := by
  unfold charge constR
  rw [mul_real,rat_real]
  norm_num
private theorem constRadNonneg : 0≤(constR m*constR (tauE 0))^2-constR charge := by
  have H := check_constant_lo (sq (m*tauE (0:Fin 7))-charge) 0 (by native_decide)
  change ((0:ℚ):ℝ)≤(constR m*constR (tauE 0))*(constR m*constR (tauE 0))-constR charge at H
  simpa only [Rat.cast_zero,pow_two] using H

private theorem x_cut_pos : (xCut (0:Fin 7):ℝ)∈Ioc (0:ℝ) 1 := by
  rw [xcutrow]; constructor <;> norm_num

private theorem both_small_common_nonnegative (b : Bool) {x : ℝ}
    (hx : x∈Ioc (0:ℝ) (xCut (0:Fin 7):ℝ)) : 0≤commonR 0 b x := by
  let d := A0 (x*x)-constR (kE (0:Fin 7))
  let v := constR m*constR (tauE (0:Fin 7))
  let t := sqrt (v^2-constR charge)
  have vpos : 0<v := by unfold v; rw [massm,trow]; norm_num
  cases b
  · rw [commonR_exact]
    simp only [if_neg Bool.false_ne_true]
    apply high_common_nonneg_small hx.1 (by rw [massm]; norm_num)
    · have bx : x^2≤(0.000156028125:ℝ)^2 := pow_le_pow_left₀ hx.1.le (by simpa only [xcutrow] using hx.2) 2
      have hk := mul_le_mul_of_nonneg_right constKle1 (sq_nonneg x)
      rw [massm,trow]
      nlinarith only [bx,hk]
    · apply A0_nonneg
      exact ⟨mul_pos hx.1 hx.1,(mul_le_of_le_one_right hx.1.le (hx.2.trans x_cut_pos.2)).trans
        (hx.2.trans x_cut_pos.2)⟩
  · rw [commonR_exact]
    simp only [if_pos rfl]
    have H : constR charge=v^2-t^2 := by
      have X : t^2=v^2-constR charge := sq_sqrt constRadNonneg
      linarith
    exact free_common_nonnegative (by rw [massm]; norm_num) (by rw [trow]; norm_num)
      constDeltaNonneg (sqrt_nonneg _) (sqrt_nonneg _)
      (add_pos_of_pos_of_nonneg vpos (sqrt_nonneg _)) H

theorem actual_small_site_lower {x : ℝ} (hx : x∈Ioc (0:ℝ) (xCut (0:Fin 7):ℝ)) :
    lR 0+constR (etaE 0*m)/x≤actualSite 0 x := by
  have xI : x∈Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.trans x_cut_pos.2⟩
  have xx : x*x∈Ioc (0:ℝ) 1 := ⟨mul_pos hx.1 hx.1,
    (mul_le_of_le_one_right hx.1.le xI.2).trans xI.2⟩
  have cc : (xCut (0:Fin 7):ℝ)*(xCut (0:Fin 7):ℝ)∈Ioc (0:ℝ) 1 :=
    ⟨mul_pos x_cut_pos.1 x_cut_pos.1,
      (mul_le_of_le_one_right x_cut_pos.1.le x_cut_pos.2).trans x_cut_pos.2⟩
  have hp := penalty_mono xx cc (mul_self_le_mul_self hx.1.le hx.2)
  have hv := mul_le_mul_of_nonneg_left (V_le_one xI) (mul_nonneg (by norm_num : (0:ℝ)≤2) constMnonneg)
  rw [lR_exact]
  have H (b : Bool) : -2*constR M-pen ((xCut (0:Fin 7):ℝ)*(xCut (0:Fin 7):ℝ))+
      constR (etaE 0*m)/x≤siteR 0 b x := by
    rw [siteR_exact]
    have hv' : 0≤constR energy*commonR 0 b x :=
      mul_nonneg (by rw [energ]; norm_num) (both_small_common_nonnegative b hx)
    linarith only [hp,hv,hv']
  unfold actualSite
  split_ifs <;> exact H _

private theorem actual_y_sites_equal_at_gap_zero {y : ℝ} (hy : (0.8556:ℝ)≤y)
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
    (y:=y) (d:=d) (by rw [massm]; norm_num) (by rw [trow]; norm_num) constDeltaNonneg
    (sqrt_nonneg _) (by linarith) dEq
  rw [siteR_exact,siteR_exact,commonR_exact,commonR_exact]
  simp only [if_pos rfl,if_neg Bool.false_ne_true,if_true]
  rw [←charge_eq] at H
  rw [H]

/-- Full source net of the original exact rank debit on the first
row true small-x, right q edge, including y=1 and the branch interface. -/
theorem actual_row1_right_small_rate_tail_net {x y : ℝ}
    (hx : x∈Ioc (0:ℝ) (xCut (0:Fin 7):ℝ))
    (hy : y∈Icc (0.8556:ℝ) 1) :
    -((stripe (0:Fin 7)).debitAllowance:ℝ)≤actualPair (0:Fin 7) 0.8556 x y-
      exactDebit ((originalSeven (0:Fin 7)).κ:ℝ) := by
  have hqr : (qRat true:ℝ)=(0.8556:ℝ) := by norm_num [qRat]
  have xI : x∈Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.trans x_cut_pos.2⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.8556).trans_le hy.1,hy.2⟩
  have qI : (qRat true:ℝ)∈Ioc (0:ℝ) 1 := by rw [hqr]; constructor <;> norm_num
  have hor : x≤(qRat true:ℝ) ∧ (qRat true:ℝ)≤y ∧ (xCut (0:Fin 7):ℝ)<y := by
    rw [hqr]
    exact ⟨hx.2.trans (by rw [xcutrow]; norm_num),hy.1,
      (by rw [xcutrow]; norm_num : (xCut (0:Fin 7):ℝ)<0.8556).trans_le hy.1⟩
  have h := FranklS31ClosedHighTail.actual_row1_right_tail_closed hy
  change (0<branchR 0 y→(goal 0:ℝ)≤_) ∧ (branchR 0 y<0→(goal 0:ℝ)≤_) ∧
    (branchR 0 y=0→(goal 0:ℝ)≤_ ∨ (goal 0:ℝ)≤_) at h
  have pay (b : Bool) (hb : siteR 0 b y=actualSite 0 y)
      (hg : (goal 0:ℝ)≤(tailExpr 0 true b (.coord 0)).real (tailEnv y)) :
      (goal 0:ℝ)≤actualPair 0 0.8556 x y := by
    rw [formulaR_exact] at hg
    have B := formulaR_le_actualPair_of_site_lower 0 true b xI yI x_cut_pos hx.2 qI hor
      (by rw [erow]; norm_num) (by rw [massm]; norm_num) (actual_small_site_lower hx) hb
    rw [hqr] at B
    exact hg.trans B
  have main : (goal 0:ℝ)≤actualPair 0 0.8556 x y := by
    rcases lt_trichotomy (branchR 0 y) 0 with hn|hz|hp
    · exact pay false (by simp [actualSite,not_le.mpr hn]) (h.2.1 hn)
    · have eq := actual_y_sites_equal_at_gap_zero hy.1 hz
      rcases h.2.2 hz with ht|hf
      · exact pay true (by simp [actualSite,hz]) ht
      · exact pay false (by simp [actualSite,hz,eq]) hf
    · exact pay true (by simp [actualSite,hp.le]) (h.1 hp)
  unfold goal at main
  rw [Rat.cast_sub] at main
  linarith only [main,exact_seven_debit_upper 0]

end
end FranklS31ActualSmallTail
#print axioms FranklS31ActualSmallTail.actual_small_site_lower
#print axioms FranklS31ActualSmallTail.actual_row1_right_small_rate_tail_net
