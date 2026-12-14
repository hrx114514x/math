import Suite.FranklS31TailTransfer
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

private theorem uniform_zeroEnv (i : ℕ) : (Box.point 0).Holds (tailEnv 0 i) := by
  cases i <;> simpa only [Rat.cast_zero] using holds_point (0:ℚ)

private theorem uniform_check_constant_lo (e : E) (r : ℚ)
    (ok : (e.intervalFast (fun _=>Box.point 0)).1=true ∧
      r≤(e.intervalFast (fun _=>Box.point 0)).2.lo) : (r:ℝ)≤constR e :=
  (Rat.cast_le.mpr ok.2).trans (intervalFast_sound e _ _ uniform_zeroEnv ok.1).1

private theorem uniform_check_constant_hi (e : E) (r : ℚ)
    (ok : (e.intervalFast (fun _=>Box.point 0)).1=true ∧
      (e.intervalFast (fun _=>Box.point 0)).2.hi≤r) : constR e≤(r:ℝ) :=
  (intervalFast_sound e _ _ uniform_zeroEnv ok.1).2.trans (Rat.cast_le.mpr ok.2)

private theorem uniform_massm : constR m=(0.6112:ℝ) := by norm_num [constR,m,C,Expr.real]
private theorem uniform_energ : constR energy=(2.12392:ℝ) := by norm_num [constR,energy,C,Expr.real]

abbrev uniformEnv : ℕ→Box := fun _=>Box.point 0

private theorem all_uniform_static_tail_checks : ∀ j : Fin 7,
    ((tauE j).intervalFast uniformEnv).1=true ∧
    (0.64:ℚ)≤((tauE j).intervalFast uniformEnv).2.lo ∧
    0<(stripe j).eta ∧
    ((kE j).intervalFast uniformEnv).1=true ∧
    ((kE j).intervalFast uniformEnv).2.hi≤1 ∧
    ((sq (m*tauE j)-charge).intervalFast uniformEnv).1=true ∧
    0≤((sq (m*tauE j)-charge).intervalFast uniformEnv).2.lo := by
  native_decide

private theorem uniform_tau_ge (j : Fin 7) : (0.64:ℝ)≤constR (tauE j) := by
  have H := all_uniform_static_tail_checks j
  simpa using uniform_check_constant_lo (tauE j) 0.64 ⟨H.1,H.2.1⟩

private theorem uniform_tau_pos (j : Fin 7) : 0<constR (tauE j) :=
  (by norm_num : (0:ℝ)<0.64).trans_le (uniform_tau_ge j)

private theorem uniform_eta_pos (j : Fin 7) : 0<constR (etaE j) := by
  change 0<((stripe j).eta:ℝ)
  exact_mod_cast (all_uniform_static_tail_checks j).2.2.1

private theorem uniform_cut_bounds (j : Fin 7) : 0<(xCut j:ℝ) ∧ (xCut j:ℝ)≤1/256 := by
  have hp : (0:ℚ)<xCut j := by
    unfold xCut
    exact lt_min (by norm_num) (div_pos (all_uniform_static_tail_checks j).2.2.1 (by norm_num))
  have hm : xCut j≤(1/256:ℚ) := min_le_left _ _
  refine ⟨by exact_mod_cast hp,?_⟩
  have H : (xCut j:ℝ)≤((1/256:ℚ):ℝ) := Rat.cast_le.mpr hm
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using H

private theorem uniform_cut_Ioc (j : Fin 7) : (xCut j:ℝ)∈Ioc (0:ℝ) 1 :=
  ⟨(uniform_cut_bounds j).1,(uniform_cut_bounds j).2.trans (by norm_num)⟩

private theorem uniform_delta_nonneg : 0≤constR hdelta := by
  simpa only [Rat.cast_zero] using uniform_check_constant_lo hdelta 0 (by native_decide)

private theorem uniform_k_le (j : Fin 7) : constR (kE j)≤1 := by
  have H := all_uniform_static_tail_checks j
  simpa only [Rat.cast_one] using uniform_check_constant_hi (kE j) 1 ⟨H.2.2.2.1,H.2.2.2.2.1⟩

private theorem uniform_charge_eq : constR charge=(0.09:ℝ)*constR hdelta := by
  unfold charge constR
  rw [mul_real,rat_real]
  norm_num

private theorem uniform_rad_nonneg (j : Fin 7) : 0≤(constR m*constR (tauE j))^2-constR charge := by
  have H := (all_uniform_static_tail_checks j).2.2.2.2.2
  have L := uniform_check_constant_lo (sq (m*tauE j)-charge) 0 H
  change ((0:ℚ):ℝ)≤(constR m*constR (tauE j))*(constR m*constR (tauE j))-constR charge at L
  simpa only [Rat.cast_zero,pow_two] using L

private theorem uniform_both_small_common_nonnegative (j : Fin 7) (b : Bool) {x : ℝ}
    (hx : x∈Ioc (0:ℝ) (xCut j:ℝ)) : 0≤commonR j b x := by
  let v := constR m*constR (tauE j)
  let t := sqrt (v^2-constR charge)
  have vpos : 0<v := mul_pos (by rw [uniform_massm]; norm_num) (uniform_tau_pos j)
  cases b
  · rw [commonR_exact]
    simp only [if_neg Bool.false_ne_true]
    apply high_common_nonneg_small hx.1 (by rw [uniform_massm]; norm_num)
    · have bx : x^2≤(1/256:ℝ)^2 :=
        pow_le_pow_left₀ hx.1.le (hx.2.trans (uniform_cut_bounds j).2) 2
      have hk := mul_le_mul_of_nonneg_right (uniform_k_le j) (sq_nonneg x)
      have hv : (0.6112:ℝ)*0.64≤v := by
        unfold v
        rw [uniform_massm]
        exact mul_le_mul_of_nonneg_left (uniform_tau_ge j) (by norm_num)
      have hv2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.6112*0.64) hv 2
      change constR (kE j)*x^2≤v^2
      nlinarith only [bx,hk,hv2]
    · apply A0_nonneg
      have h1 : x≤1 := hx.2.trans (uniform_cut_Ioc j).2
      exact ⟨mul_pos hx.1 hx.1,(mul_le_of_le_one_right hx.1.le h1).trans h1⟩
  · rw [commonR_exact]
    simp only [if_pos rfl]
    have H : constR charge=v^2-t^2 := by
      have X : t^2=v^2-constR charge := sq_sqrt (uniform_rad_nonneg j)
      linarith
    exact free_common_nonnegative (by rw [uniform_massm]; norm_num) (uniform_tau_pos j).le
      uniform_delta_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
      (add_pos_of_pos_of_nonneg vpos (sqrt_nonneg _)) H

private theorem uniform_M_nonneg : 0≤constR M := by
  simpa only [Rat.cast_zero] using uniform_check_constant_lo M 0 (by native_decide)

theorem uniform_actual_small_site_lower (j : Fin 7) {x : ℝ} (hx : x∈Ioc (0:ℝ) (xCut (j):ℝ)) :
    lR j+constR (etaE j*m)/x≤actualSite j x := by
  have xI : x∈Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.trans (uniform_cut_Ioc j).2⟩
  have xx : x*x∈Ioc (0:ℝ) 1 := ⟨mul_pos hx.1 hx.1,
    (mul_le_of_le_one_right hx.1.le xI.2).trans xI.2⟩
  have cc : (xCut (j):ℝ)*(xCut (j):ℝ)∈Ioc (0:ℝ) 1 :=
    ⟨mul_pos (uniform_cut_Ioc j).1 (uniform_cut_Ioc j).1,
      (mul_le_of_le_one_right (uniform_cut_Ioc j).1.le (uniform_cut_Ioc j).2).trans (uniform_cut_Ioc j).2⟩
  have hp := penalty_mono xx cc (mul_self_le_mul_self hx.1.le hx.2)
  have hv := mul_le_mul_of_nonneg_left (V_le_one xI) (mul_nonneg (by norm_num : (0:ℝ)≤2) uniform_M_nonneg)
  rw [lR_exact]
  have H (b : Bool) : -2*constR M-pen ((xCut (j):ℝ)*(xCut (j):ℝ))+
      constR (etaE j*m)/x≤siteR j b x := by
    rw [siteR_exact]
    have hv' : 0≤constR energy*commonR j b x :=
      mul_nonneg (by rw [uniform_energ]; norm_num) (uniform_both_small_common_nonnegative j b hx)
    linarith only [hp,hv,hv']
  unfold actualSite
  split_ifs <;> exact H _

theorem uniform_actual_y_sites_equal_at_gap_zero (j : Fin 7) {y : ℝ} (hy : (0.18:ℝ)≤y)
    (h : branchR j y=0) : siteR j true y=siteR j false y := by
  have yp : 0<y := by linarith
  have ve := branchR_exact (j) y
  rw [h] at ve
  let d := A0 (y*y)-constR (kE j)
  have dEq : d*y^2=(constR m*constR (tauE j))^2 := by
    have E : A0 (y*y)*(y*y)=binEntropy (y*y) := by
      unfold A0
      rw [FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
      exact div_mul_cancel₀ _ (mul_ne_zero yp.ne' yp.ne')
    unfold d
    rw [pow_two y,sub_mul,E]
    linarith only [ve]
  have H := common_branches_match_on_interface (m:=constR m) (τ:=constR (tauE j))
    (δ:=constR hdelta) (t:=sqrt ((constR m*constR (tauE j))^2-constR charge))
    (y:=y) (d:=d) (by rw [uniform_massm]; norm_num) (uniform_tau_pos j) uniform_delta_nonneg
    (sqrt_nonneg _) (by linarith) dEq
  rw [siteR_exact,siteR_exact,commonR_exact,commonR_exact]
  simp only [if_pos rfl,if_neg Bool.false_ne_true,if_true]
  rw [←uniform_charge_eq] at H
  rw [H]

def actualTailAux (j : Fin 7) (right : Bool) (y : ℝ) : Prop :=
  (0<branchR j y→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y)) ∧
  (branchR j y<0→(goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) ∧
  (branchR j y=0→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y) ∨
    (goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y))

theorem actual_uniform_endpoint_small_rate_tail_net (j : Fin 7) (right : Bool) {x y : ℝ}
    (hx : x∈Ioc (0:ℝ) (xCut (j):ℝ))
    (hy : y∈Icc (qRat right:ℝ) 1) (h : actualTailAux j right y) :
    -((stripe (j)).debitAllowance:ℝ)≤actualPair (j) (qRat right:ℝ) x y-
      exactDebit ((originalSeven (j)).κ:ℝ) := by
  have xI : x∈Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.trans (uniform_cut_Ioc j).2⟩
  have qlo : (0.85248:ℝ)≤(qRat right:ℝ) := by cases right <;> norm_num [qRat]
  have qI : (qRat right:ℝ)∈Ioc (0:ℝ) 1 := by cases right <;> constructor <;> norm_num [qRat]
  have yI : y∈Ioc (0:ℝ) 1 := ⟨qI.1.trans_le hy.1,hy.2⟩
  have cutlt : (xCut j:ℝ)<(qRat right:ℝ) :=
    (uniform_cut_bounds j).2.trans_lt ((by norm_num : (1/256:ℝ)<0.85248).trans_le qlo)
  have hor : x≤(qRat right:ℝ) ∧ (qRat right:ℝ)≤y ∧ (xCut (j):ℝ)<y :=
    ⟨hx.2.trans cutlt.le,hy.1,cutlt.trans_le hy.1⟩
  unfold actualTailAux at h
  have pay (b : Bool) (hb : siteR j b y=actualSite j y)
      (hg : (goal j:ℝ)≤(tailExpr j right b (.coord 0)).real (tailEnv y)) :
      (goal j:ℝ)≤actualPair j (qRat right:ℝ) x y := by
    rw [formulaR_exact] at hg
    have B := formulaR_le_actualPair_of_site_lower j right b xI yI (uniform_cut_Ioc j) hx.2 qI hor
      (uniform_eta_pos j).le (by rw [uniform_massm]; norm_num) (uniform_actual_small_site_lower j hx) hb
    exact hg.trans B
  have main : (goal j:ℝ)≤actualPair j (qRat right:ℝ) x y := by
    rcases lt_trichotomy (branchR j y) 0 with hn|hz|hp
    · exact pay false (by simp [actualSite,not_le.mpr hn]) (h.2.1 hn)
    · have eq := uniform_actual_y_sites_equal_at_gap_zero j ((by norm_num : (0.18:ℝ)≤0.85248).trans (qlo.trans hy.1)) hz
      rcases h.2.2 hz with ht|hf
      · exact pay true (by simp [actualSite,hz]) ht
      · exact pay false (by simp [actualSite,hz,eq]) hf
    · exact pay true (by simp [actualSite,hp.le]) (h.1 hp)
  unfold goal at main
  rw [Rat.cast_sub] at main
  linarith only [main,exact_seven_debit_upper j]


private theorem uniform_actual_site_in_fitted_stripe (j : Fin 7) {v : ℝ} (hv : v∈Icc (0.85248:ℝ) 0.8556) :
    actualSite (j) v =
      (siteE (j) (.coord 0)).real (FranklS31SevenSingleton.env v) := by
  have hp : 0<branchR (j) v := by
    change 0<(FranklS31DiagonalPairs.branchGap (j) (.coord 0)).real (tailEnv v)
    rw [FranklS31FittedBandBranch.branch_eq_gap]
    exact FranklS31FittedBandBranch.true_band_j_uses_free_branch j hv
  rw [actualSite,if_pos hp.le]
  rfl

/-- The verified left and right small-rate certificates, together with
the original singleton on the part where y truncates the fitted stripe,
give every admissible q in the closed stripe. -/
theorem actual_uniform_full_fitted_small_rate_tail_net (j : Fin 7) {x y q : ℝ}
    (hx : x∈Ioc (0:ℝ) (xCut (j):ℝ))
    (hy : y∈Icc (0.85248:ℝ) 1)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (hqy : q≤y)
    (hL : actualTailAux j false y)
    (hH : (0.8556:ℝ)≤y → actualTailAux j true y) :
    -((stripe (j)).debitAllowance:ℝ)≤actualPair j q x y-
      exactDebit ((originalSeven (j)).κ:ℝ) := by
  let debit := exactDebit ((originalSeven (j)).κ:ℝ)
  let allowance : ℝ := (stripe (j)).debitAllowance
  let Z := constR z
  have hz : 0<Z := by
    change 0<z.real (tailEnv 0)
    rw [mass_eval]
    norm_num
  let L := (debit-allowance)/Z
  have xI : x∈Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.trans (uniform_cut_Ioc j).2⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85248).trans_le hy.1,hy.2⟩
  have cutlt : (xCut j:ℝ)<0.85248 := (uniform_cut_bounds j).2.trans_lt (by norm_num)
  have xql : x<0.85248 := hx.2.trans_lt cutlt
  have hxy : x<y := xql.trans_le hy.1
  have qI : q∈Icc x y := ⟨xql.le.trans hq.1,hqy⟩
  have floor_bound (r : ℝ)
      (hr : -allowance≤actualPair j r x y-debit) :
      L≤FranklS31TwoRateWeight.rowPair x y (constR (fixedE j)) (constR βE)
        (actualSite j x) (actualSite j y) (centerQ j) (stripe j).ξ r := by
    apply (div_le_iff₀ hz).2
    change -allowance≤Z*FranklS31TwoRateWeight.rowPair x y (constR (fixedE j)) (constR βE)
        (actualSite j x) (actualSite j y) (centerQ j) (stripe j).ξ r-debit at hr
    linarith only [hr]
  have H := FranklS31TwoRateWeight.pair_stripe_endpoint_or_singleton
    (a:=constR (fixedE j)) (β:=constR βE) (sx:=actualSite j x) (sy:=actualSite j y)
    (fc:=(centerQ j:ℝ)) (ξ:=((stripe j).ξ:ℝ)) (L:=L)
    xI yI hxy (by constructor <;> norm_num) (by constructor <;> norm_num) hq qI
    (fun _=>floor_bound 0.85248 (by
      have h := actual_uniform_endpoint_small_rate_tail_net j false hx
        (show y∈Icc (qRat false:ℝ) 1 from by simpa [qRat] using hy) hL
      simpa [qRat] using h))
    (fun hp=>floor_bound 0.8556 (by
      have h := actual_uniform_endpoint_small_rate_tail_net j true hx
        (show y∈Icc (qRat true:ℝ) 1 from by exact ⟨by simpa [qRat] using hp.2,hy.2⟩) (hH hp.2)
      simpa [qRat] using h))
    (fun hxFit=>(not_lt_of_ge hxFit.1 xql).elim)
    (by
      intro hyFit
      rw [uniform_actual_site_in_fitted_stripe j hyFit]
      apply (div_le_iff₀ hz).2
      have hs := all_seven_original_singleton_net (j) hyFit
      rw [singleton_matches] at hs
      change -allowance≤(0.6112:ℝ)^2*FranklS31TwoRateWeight.rowSingleton y (constR (fixedE j))
        (constR βE) ((siteE (j) (.coord 0)).real (FranklS31SevenSingleton.env y))
        (centerQ j) (stripe j).ξ-debit at hs
      have ez : Z=(0.6112:ℝ)^2 := mass_eval (tailEnv 0)
      rw [ez]
      linarith only [hs])
  have H' := (div_le_iff₀ hz).1 H
  change -allowance≤Z*FranklS31TwoRateWeight.rowPair x y (constR (fixedE j)) (constR βE)
    (actualSite j x) (actualSite j y) (centerQ j) (stripe j).ξ q-debit
  linarith only [H']


end
end FranklS31ActualSmallTail
#print axioms FranklS31ActualSmallTail.uniform_actual_small_site_lower
#print axioms FranklS31ActualSmallTail.uniform_actual_y_sites_equal_at_gap_zero
#print axioms FranklS31ActualSmallTail.actual_uniform_full_fitted_small_rate_tail_net
