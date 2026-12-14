import Suite.FranklS31RowFourMixedCentered

namespace FranklS31RowFourSeam
open Set Real Filter Asymptotics
open scoped Topology
open FranklS31CenteredDerivative
open FranklS31ActualSmallTail
open FranklS31TailNumerics (tailEnv)
open FranklS31InsideFittedBand (tauE etaE kE)
open FranklS31TightRowOne (m M energy hdelta)
open FranklS31RowFourMixedCenteredEval (shiftE realSite siteDerivative site_eval)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

theorem constrained_sub_free_square {k τ m x : ℝ} (hx : x≠0) (hm : m≠0)
    (hD : 0≤siteD k x) :
    commonConstrained k τ m x-commonFree k τ x =
      (x*sqrt (siteD k x)-m*τ)^2/(m*x) := by
  have E := Real.sq_sqrt hD
  unfold commonConstrained commonFree
  field_simp [hx,hm]
  linear_combination -(x^2) * E

theorem matching_seam_slopes {k τ m x : ℝ} (hx : 0<x) (hm : 0<m) (ht : 0<τ)
    (hb : x^2*siteD k x=(m*τ)^2) :
    0<siteD k x ∧ x*sqrt (siteD k x)=m*τ ∧
      commonConstrained k τ m x=commonFree k τ x ∧
      (siteD k x+x*siteDs x)/m-m*τ^2/x^2=τ*siteDs x/sqrt (siteD k x) := by
  have hP : 0<m*τ := mul_pos hm ht
  have D : 0<siteD k x := by
    by_contra! h
    have E := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) h
    rw [hb] at E
    exact (not_lt_of_ge E) (sq_pos_of_pos hP)
  let s := sqrt (siteD k x)
  have hs : 0<s := Real.sqrt_pos.2 D
  have Es : s^2=siteD k x := Real.sq_sqrt D.le
  have E : (x*s)^2=(m*τ)^2 := by
    rw [mul_pow,Es,hb]
  have E' : (x*s-m*τ)*(x*s+m*τ)=0 := by nlinarith only [E]
  have M : x*s=m*τ := by
    rcases mul_eq_zero.mp E' with L|R
    · exact sub_eq_zero.mp L
    · exact False.elim ((add_pos (mul_pos hx hs) hP).ne' R)
  have lower : m*τ^2/x^2=siteD k x/m := by
    apply (div_eq_div_iff (sq_pos_of_pos hx).ne' hm.ne').2
    nlinarith only [hb]
  have slope : x*siteDs x/m=τ*siteDs x/s := by
    apply (div_eq_div_iff hm.ne' hs.ne').2
    linear_combination siteDs x*M
  refine ⟨D,M,?_,?_⟩
  · apply sub_eq_zero.mp
    rw [constrained_sub_free_square hx.ne' hm.ne' D.le]
    change (x*s-m*τ)^2/(m*x)=0
    rw [M,sub_self,zero_pow (by decide),zero_div]
  · change _=τ*siteDs x/s
    rw [lower,←slope]
    ring

/-- A selector of two functions with equal value and equal first
derivative at the point, even when the selector changes on every
neighborhood, has their common derivative. -/
theorem derivative_splice {f g : ℝ→ℝ} {p : ℝ→Prop} [DecidablePred p] {x a : ℝ}
    (F : HasDerivAt f a x) (G : HasDerivAt g a x) (eq : f x=g x) :
    HasDerivAt (fun y => if p y then f y else g y) a x := by
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff] at F G ⊢
  intro c hc
  filter_upwards [F hc,G hc] with y hf hg
  have E : (if p x then f x else g x)=f x := by
    split <;> simp_all
  rw [E]
  by_cases h : p y
  · simpa only [if_pos h] using hf
  · simpa only [if_neg h,eq] using hg

abbrev k4 : ℝ := constR (kE 3)
abbrev t4 : ℝ := constR (tauE 3)
abbrev m4 : ℝ := constR m
abbrev δ4 : ℝ := constR hdelta
abbrev shift4 : ℝ := shiftE.real (fun _ => 0)

private theorem hm4 : 0<m4 := by
  change 0<m.real (tailEnv 0)
  norm_num [m,FranklS31TightRowOne.C,FranklS31Directed.Expr.real]

private theorem ht4 : 0<t4 := by
  change (0:ℝ)<((0.6865612:ℚ):ℝ)
  norm_num

theorem row_four_branch_as_square (x : ℝ) (hx : 0<x) :
    branchR (3:Fin 7) x = x^2*siteD k4 x-(m4*t4)^2 := by
  rw [branchR_exact]
  unfold siteD A0
  rw [FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  field_simp [hx.ne']
  ring

theorem row_four_siteR_is_realSite (b : Bool) (x : ℝ) :
    siteR (3:Fin 7) b x=realSite b x := by
  unfold siteR
  exact site_eval (tailEnv x) b (.coord 0)

private theorem fixed_site_deriv_free {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (hd : 0<siteD k4 x) (hg : 0<extraGain k4 δ4 shift4 x) :
    HasDerivAt (realSite true) (siteDerivative true x) x := by
  exact site_derivative (constR M) (constR energy) (constR (etaE 3)) m4
    (commonFreeHinge k4 t4 m4 δ4 shift4) hx
      (commonFreeHinge_inactive_derivative k4 t4 m4 δ4 shift4 hx hd.ne' hg)

private theorem fixed_site_deriv_constrained {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (realSite false) (siteDerivative false x) x := by
  exact site_derivative (constR M) (constR energy) (constR (etaE 3)) m4
    (commonConstrained k4 t4 m4) hx (commonConstrained_derivative k4 t4 m4 hx)

theorem row_four_seam_value_slope_actual {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (HB : branchR (3:Fin 7) x=0) (hg : 0<extraGain k4 δ4 shift4 x) :
    siteR (3:Fin 7) true x=siteR (3:Fin 7) false x ∧
    siteDerivative true x=siteDerivative false x ∧
    HasDerivAt (actualSite (3:Fin 7)) (siteDerivative true x) x := by
  rw [row_four_branch_as_square x hx.1] at HB
  obtain ⟨D,_,value,slope⟩ := matching_seam_slopes hx.1 hm4 ht4 (sub_eq_zero.mp HB)
  have hv : realSite true x=realSite false x := by
    unfold realSite
    simp only [if_true,if_false,Bool.false_eq_true]
    have C : commonFreeHinge k4 t4 m4 δ4 shift4 x=commonFree k4 t4 x := by
      unfold commonFreeHinge
      rw [min_eq_left hg.le,zero_div,add_zero]
    change _ + constR energy*commonFreeHinge k4 t4 m4 δ4 shift4 x+_ =
      _+constR energy*commonConstrained k4 t4 m4 x+_
    rw [C,value]
  have hd : siteDerivative true x=siteDerivative false x := by
    unfold siteDerivative
    simp only [if_true,if_false,Bool.false_eq_true]
    have E : (siteD ((kE 3).real (fun _=>0)) x+x*siteDs x)/(m.real (fun _=>0))-
        (m.real (fun _=>0))*((tauE 3).real (fun _=>0))^2/x^2 =
        (tauE 3).real (fun _=>0)*siteDs x/sqrt (siteD ((kE 3).real (fun _=>0)) x) := slope
    rw [E]
  refine ⟨?_,hd,?_⟩
  · simpa only [row_four_siteR_is_realSite] using hv
  · have G := fixed_site_deriv_constrained hx
    rw [←hd] at G
    unfold actualSite
    simp_rw [row_four_siteR_is_realSite]
    exact derivative_splice (fixed_site_deriv_free hx D hg) G hv

/-- Even off the free branch, the true free/hinged expression is a
valid lower bound on the actual Row4 site whenever its root is real. -/
theorem row_four_free_site_le_actual {x : ℝ} (hx : 0<x) (hD : 0≤siteD k4 x) :
    siteR (3:Fin 7) true x≤actualSite (3:Fin 7) x := by
  unfold actualSite
  split_ifs with B
  · exact le_rfl
  · rw [row_four_siteR_is_realSite,row_four_siteR_is_realSite]
    have hC : commonFree k4 t4 x≤commonConstrained k4 t4 m4 x := by
      apply sub_nonneg.mp
      rw [constrained_sub_free_square hx.ne' hm4.ne' hD]
      exact div_nonneg (sq_nonneg _) (mul_nonneg hm4.le hx.le)
    have hH : commonFreeHinge k4 t4 m4 δ4 shift4 x≤commonFree k4 t4 x := by
      unfold commonFreeHinge commonFree
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (min_le_left _ _) hm4.le)
    have hE : 0≤constR energy := by
      change (0:ℝ)≤((2.12392:ℚ):ℝ)
      norm_num
    unfold realSite
    simp only [if_true,if_false,Bool.false_eq_true]
    change _ + constR energy*commonFreeHinge k4 t4 m4 δ4 shift4 x+_ ≤
      _+constR energy*commonConstrained k4 t4 m4 x+_
    have J := mul_le_mul_of_nonneg_left (hH.trans hC) hE
    linarith only [J]

theorem row_four_mixed_analytic_le_actual (q : ℚ) (x y : ℝ)
    (hx : x∈Ioc (0:ℝ) 1) (hy : y∈Ioc (0:ℝ) 1) (hq : (q:ℝ)∈Ioc (0:ℝ) 1)
    (hxy : x<y) (hqy : (q:ℝ)≤y)
    (hD : 0≤siteD k4 x) (hY : branchR (3:Fin 7) y<0) :
    FranklS31RowFourMixedCentered.realScore q x y ≤ actualPair (3:Fin 7) q x y := by
  let w := FranklS31TwoRateWeight.twoRateWeight q x y
  have w0 : 0≤w := div_nonneg
    (sub_nonneg.mpr (A0_anti_Ioc.antitoneOn hq hy hqy))
    (sub_nonneg.mpr ((A0_anti_Ioc hx hy hxy).le))
  have hZ : 0≤constR FranklS31TightRowOne.z := by
    change 0≤FranklS31TightRowOne.z.real (tailEnv 0)
    rw [FranklS31InsideFittedBand.mass_eval]
    norm_num
  have hX := row_four_free_site_le_actual hx.1 hD
  rw [row_four_siteR_is_realSite] at hX
  have HY : actualSite (3:Fin 7) y=realSite false y := by
    rw [actualSite,if_neg (not_le.mpr hY),row_four_siteR_is_realSite]
  unfold FranklS31RowFourMixedCentered.realScore FranklS31RowFourMixedCentered.realFixed
  unfold pairScore actualPair FranklS31TwoRateWeight.rowPair
  simp only [HY]
  have wE : weight (A0 q) x y=w := rfl
  rw [wE]
  have N : FranklS31FeatureGram.s31HighN=(0.015095317:ℝ) := by norm_num [FranklS31FeatureGram.s31HighN]
  rw [N]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [mul_le_mul_of_nonneg_left hX w0]) hZ

end
end FranklS31RowFourSeam
#print axioms FranklS31RowFourSeam.constrained_sub_free_square
#print axioms FranklS31RowFourSeam.derivative_splice
#print axioms FranklS31RowFourSeam.row_four_seam_value_slope_actual

#print axioms FranklS31RowFourSeam.row_four_mixed_analytic_le_actual
