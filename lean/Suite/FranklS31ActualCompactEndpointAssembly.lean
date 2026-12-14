import Suite.FranklS31TailAllSevenActual

namespace FranklS31ActualCompactEndpointAssembly
open Set
open FranklS31ActualSmallTail FranklS31SevenSingleton FranklS31AllOriginalRankDebits
open FranklS31OriginalDebitDifference FranklS31InsideFittedBand FranklS31TwoRateWeight
open FranklS31TailNumerics
open FranklS31TightRowOne (z)

noncomputable def debit (j : Fin 7) : ℝ := exactDebit ((originalSeven j).κ:ℝ)
noncomputable def loss (j : Fin 7) : ℝ := (stripe j).debitAllowance
noncomputable def singletonActual (j : Fin 7) (q : ℝ) : ℝ :=
  constR z * rowSingleton q (constR (fixedE j)) (constR βE) (actualSite j q)
    (centerQ j) (stripe j).ξ

theorem actual_site_in_original_fitted_stripe (j : Fin 7) {v : ℝ}
    (hv : v∈Icc (0.85248:ℝ) 0.8556) :
    actualSite j v = (siteE j (.coord 0)).real (FranklS31SevenSingleton.env v) := by
  have hp : 0 < branchR j v := by
    change 0 < (FranklS31DiagonalPairs.branchGap j (.coord 0)).real (tailEnv v)
    rw [FranklS31FittedBandBranch.branch_eq_gap]
    exact FranklS31FittedBandBranch.true_band_j_uses_free_branch j hv
  rw [actualSite,if_pos hp.le]
  rfl

theorem singleton_net (j : Fin 7) {v : ℝ} (hv : v∈Icc (0.85248:ℝ) 0.8556) :
    -loss j≤singletonActual j v-debit j := by
  have h := all_seven_original_singleton_net j hv
  rw [singleton_matches] at h
  unfold singletonActual
  rw [actual_site_in_original_fitted_stripe j hv,show constR z=(0.6112:ℝ)^2 from mass_eval (tailEnv 0)]
  exact h

theorem compact_endpoint_coverage_yields_original_all_q {j : Fin 7} {x y q : ℝ}
    (hx : x∈Ioc (0:ℝ) 1) (hy : y∈Ioc (0:ℝ) 1)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (fit : q∈Icc x y)
    (L : 0.85248∈Icc x y → -loss j≤actualPair j 0.85248 x y-debit j)
    (H : 0.8556∈Icc x y → -loss j≤actualPair j 0.8556 x y-debit j) :
    -loss j≤actualPair j q x y-debit j := by
  have Z : 0 < constR z := by change 0 < z.real (tailEnv 0); rw [mass_eval]; norm_num
  rcases eq_or_lt_of_le (fit.1.trans fit.2) with e|xy
  · have exq : q=x := le_antisymm (fit.2.trans_eq e.symm) fit.1
    subst y
    subst q
    have S := singleton_net j hq
    change -loss j≤constR z*rowPair x x (constR (fixedE j)) (constR βE)
      (actualSite j x) (actualSite j x) (centerQ j) (stripe j).ξ x-debit j
    rw [rowPair_right_singleton]
    exact S
  · let floor := (debit j-loss j)/constR z
    have bound (r : ℝ) (hr : -loss j≤actualPair j r x y-debit j) :
        floor≤rowPair x y (constR (fixedE j)) (constR βE)
          (actualSite j x) (actualSite j y) (centerQ j) (stripe j).ξ r := by
      apply (div_le_iff₀ Z).2
      change debit j-loss j≤_
      unfold actualPair at hr
      linarith only [hr]
    have sb (r : ℝ) (hr : r∈Icc (0.85248:ℝ) 0.8556) :
        floor≤rowSingleton r (constR (fixedE j)) (constR βE)
          (actualSite j r) (centerQ j) (stripe j).ξ := by
      apply (div_le_iff₀ Z).2
      change debit j-loss j≤_
      have S := singleton_net j hr
      unfold singletonActual at S
      linarith only [S]
    have C := pair_stripe_endpoint_or_singleton
      (a:=constR (fixedE j)) (β:=constR βE) (sx:=actualSite j x) (sy:=actualSite j y)
      (fc:=(centerQ j:ℝ)) (ξ:=((stripe j).ξ:ℝ)) (L:=floor)
      hx hy xy (by constructor <;> norm_num) (by constructor <;> norm_num) hq fit
      (fun p=>bound 0.85248 (L p)) (fun p=>bound 0.8556 (H p)) (sb x) (sb y)
    have W := (div_le_iff₀ Z).1 C
    change debit j-loss j≤_ at W
    unfold actualPair
    linarith only [W]

/-- The analytic tail and true singleton law remove all open endpoints and
interior fitted-q testing. A remaining numerical proof may be restricted to
the two compact x/y endpoint rectangles, including the original y=1 edge. -/
theorem original_all_fitted_from_compact_two_endpoint_rectangles
    (compact : ∀ (j : Fin 7) (right : Bool) (x y : ℝ),
      x∈Icc (xCut j:ℝ) (qRat right:ℝ) →
      y∈Icc (qRat right:ℝ) 1 → x<y →
      -loss j≤actualPair j (qRat right:ℝ) x y-debit j)
    (j : Fin 7) {x y q : ℝ} (hx : x∈Ioc (0:ℝ) 1) (hy : y∈Ioc (0:ℝ) 1)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (fit : q∈Icc x y) :
    -loss j≤actualPair j q x y-debit j := by
  by_cases h : x≤(xCut j:ℝ)
  · exact actual_all_seven_full_fitted_small_rate_tail_net j ⟨hx.1,h⟩
      ⟨hq.1.trans fit.2,hy.2⟩ hq fit.2
  · have next (right : Bool) (p : (qRat right:ℝ)∈Icc x y) :
        -loss j≤actualPair j (qRat right:ℝ) x y-debit j := by
      rcases eq_or_lt_of_le (p.1.trans p.2) with e|xy
      · have hX : (qRat right:ℝ)=x := le_antisymm (p.2.trans_eq e.symm) p.1
        have hY : (qRat right:ℝ)=y := hX.trans e
        rw [←hX,←hY]
        change -loss j≤constR z*rowPair (qRat right:ℝ) (qRat right:ℝ)
          (constR (fixedE j)) (constR βE) (actualSite j (qRat right:ℝ))
          (actualSite j (qRat right:ℝ)) (centerQ j) (stripe j).ξ (qRat right:ℝ)-debit j
        rw [rowPair_right_singleton]
        exact singleton_net j (by cases right <;> norm_num [qRat,Set.mem_Icc])
      · exact compact j right x y ⟨le_of_lt (lt_of_not_ge h),p.1⟩ ⟨p.2,hy.2⟩ xy
    exact compact_endpoint_coverage_yields_original_all_q hx hy hq fit
      (by simpa [qRat] using next false) (by simpa [qRat] using next true)

end FranklS31ActualCompactEndpointAssembly
#print axioms FranklS31ActualCompactEndpointAssembly.original_all_fitted_from_compact_two_endpoint_rectangles
