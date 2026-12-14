import Suite.FKSFourLeaf

namespace FKS
noncomputable section
set_option maxHeartbeats 400000

/-- Rank-five-and-above star residual from the manuscript's star envelope.
Here `M = max 4 m`, and `D` is the mass covered by rank at least five. -/
theorem star_residual_large (u v w D M t surcharge B : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 2/3) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hM : 4 ≤ M) (hMt : M ≤ t) (ht : 5 ≤ t)
    (hv : v ≤ (9/14)*(2/3-u)) (hs : surcharge ≤ 4/(3*M))
    (hB : B ≤ 2*u/3+(13/21-(25/126)*u)*v+(1/3+surcharge-u)*w
        -1/3-(u-D)^2/M-(t-1)*w^2) :
    B ≤ (1/3-w)*(D+(M-4)/(3*M)) := by
  have hMp : 0 < M := by linarith
  let p := 1/M
  have hp : 0 ≤ p := by positivity
  have hMp1 : M*p = 1 := by simpa [p,one_div] using mul_inv_cancel₀ (ne_of_gt hMp)
  have hp' : p ≤ 1/4 := by
    unfold p
    apply (div_le_iff₀ hMp).mpr
    linarith only [hM]
  have hDcoef : 2*u*p-1/3 ≤ 0 := by
    have H := mul_le_mul_of_nonneg_left hp' hu
    linarith only [H,hu']
  have hDsq : (2*u*p-1/3)*D+w*D-p*D^2 ≤ M*w^2/4 := by
    have H1 := mul_nonpos_of_nonpos_of_nonneg hDcoef hD
    have H2 : 0 ≤ (2*D-M*w)^2*p := mul_nonneg (sq_nonneg _) hp
    have H3 : M^2*p = M := by rw [pow_two,mul_assoc,hMp1,mul_one]
    have H4 : (2*D-M*w)^2*p = 4*p*D^2-4*D*w+M*w^2 := by
      calc
        _ = 4*p*D^2-4*D*w*(M*p)+(M^2*p)*w^2 := by ring
        _ = _ := by rw [hMp1,H3]; ring
    rw [H4] at H2
    linarith only [H1,H2]
  have hcoef : 0 ≤ 13/21-(25/126)*u := by linarith only [hu']
  have hV := mul_le_mul_of_nonneg_left hv hcoef
  have hS : (surcharge-(4/3)*p)*w ≤ 0 := by
    have H : 4/(3*M) = (4/3)*p := by
      unfold p
      field_simp [ne_of_gt hMp] <;> ring
    rw [H] at hs
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hw
  have hquad : (11:ℝ)/4 ≤ t-1-M/4 := by linarith only [ht,hMt]
  have hW := mul_le_mul_of_nonneg_right hquad (sq_nonneg w)
  have hWmax : (2/3-u)*w-(11/4)*w^2 ≤ (2/3-u)^2/11 := by
    nlinarith only [sq_nonneg (w-2*(2/3-u)/11)]
  have hdiv : (M-4)/(3*M) = 1/3-(4/3)*p := by
    unfold p
    field_simp [ne_of_gt hMp]
    <;> ring
  have hpoly : (u-D)^2/M = p*(u-D)^2 := by unfold p; ring
  rw [hpoly] at hB
  rw [hdiv]
  have hsum : B-(1/3-w)*(D+(1/3-(4/3)*p)) ≤
      (2/3-u)*(-2/3+(u+2/3)*p+(9/14)*(13/21-(25/126)*u)+(2/3-u)/11) := by
    calc
      _ ≤ 2*u/3+(13/21-(25/126)*u)*v - 4/9+(4/9)*p-p*u^2
          +(2/3-u)*w-(t-1-M/4)*w^2 := by nlinarith only [hB,hDsq,hS]
      _ ≤ 2*u/3+(13/21-(25/126)*u)*((9/14)*(2/3-u)) - 4/9+(4/9)*p-p*u^2
          +(2/3-u)^2/11 := by linarith only [hV,hW,hWmax]
      _ = _ := by ring
  have hpp := mul_le_mul_of_nonneg_left hp' (show 0 ≤ u+2/3 by linarith)
  have hbr : -2/3+(u+2/3)*p+(9/14)*(13/21-(25/126)*u)+(2/3-u)/11 ≤ 0 := by
    linarith only [hpp,hu']
  linarith only [hsum, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu') hbr]

/-- Keeping the full leaf variance instead of compressing it into the rank
five credit. This proves the real-valued precursor of formula (rq). -/
theorem star_residual_variance (u v w p surcharge B V₀ : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 2/3) (hw : 0 ≤ w) (hw' : w < 1/3)
    (hp : 0 ≤ p) (hp' : p ≤ 1/5) (hV : 0 ≤ V₀)
    (hv : v ≤ (9/14)*(2/3-u)) (hs : surcharge ≤ (4/3)*p)
    (hB : B ≤ 2*u/3+(13/21-(25/126)*u)*v+(1/3+surcharge-u)*w
        -1/3-p*u^2-V₀-4*w^2) :
    B/(1/3-w) ≤ 1/3-(4/3)*p-(64/245)*(2/3-u)-3*V₀ := by
  have hcoef : 0 ≤ 13/21-(25/126)*u := by linarith only [hu']
  have hV' := mul_le_mul_of_nonneg_left hv hcoef
  have hS := mul_le_mul_of_nonneg_right hs hw
  have hWmax : (2/3-u)*w-4*w^2 ≤ (2/3-u)^2/16 := by
    nlinarith only [sq_nonneg (w-(2/3-u)/8)]
  have hsum : B-(1/3-w)*(1/3-(4/3)*p) ≤
      -V₀+(2/3-u)*(-2/3+(u+2/3)*p+(9/14)*(13/21-(25/126)*u)+(2/3-u)/16) := by
    calc
      _ ≤ 2*u/3+(13/21-(25/126)*u)*((9/14)*(2/3-u)) - 4/9+(4/9)*p-p*u^2
          +(2/3-u)^2/16-V₀ := by linarith only [hB,hS,hV',hWmax]
      _ = _ := by ring
  have hpp := mul_le_mul_of_nonneg_left hp' (show 0 ≤ u+2/3 by linarith)
  have hbr : -2/3+(u+2/3)*p+(9/14)*(13/21-(25/126)*u)+(2/3-u)/16 ≤ -(64/735) := by
    linarith only [hpp,hu']
  have hD := mul_le_mul_of_nonneg_left hbr (sub_nonneg.mpr hu')
  apply (div_le_iff₀ (sub_pos.mpr hw')).mpr
  have Hz : 0 ≤ (64/245)*(2/3-u)+3*V₀ :=
    add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu')) (mul_nonneg (by norm_num) hV)
  have HH := mul_nonneg hw Hz
  nlinarith only [hsum,hD,HH]

/-- Completing the real square to pay the remaining variance using the
credit from rank at least three. `s=q/t` and `c=√(q(t-q)/t)`. -/
theorem star_residual_q (u d r credit variance c s : ℝ)
    (hu : u ≤ 2/3) (hs : 0 ≤ s) (hv : 0 ≤ variance)
    (hB : d ≤ r-(64/245)*(2/3-u)-3*variance)
    (hcred : (25/126)*((1-s)*u-Real.sqrt variance*c) ≤ credit) :
    d-credit ≤ r-(2/3)*(25/126)*(1-s)+(25/126)^2*c^2/12 := by
  have hc3 : 0 ≤ 64/245-(25/126)*(1-s) := by linarith only [hs]
  have hm := mul_nonneg hc3 (sub_nonneg.mpr hu)
  have hSq := Real.sq_sqrt hv
  have hCS := sq_nonneg (Real.sqrt variance-(25/126)*c/6)
  nlinarith only [hm,hSq,hCS,hB,hcred]

/-- Equation (rho) at four leaves when all four covering ranks are at most
four, after the actual overlap envelope and the four-leaf square sum. -/
theorem star_residual_four (u w B : ℝ) (hu : u ≤ 2/3)
    (hB : B ≤ LeanSuite.FKSFourLeaf.envelope u w-u^2/4) :
    B ≤ (1/3-w)/160 := by
  have H := LeanSuite.FKSFourLeaf.all_four_low_rank u w hu
  linarith only [H,hB]

/-- At four leaves, a covering two-edge hitting two leaves pays the entire
residual using the extra-intersection credit `2w`. -/
theorem star_residual_four_double_cover (u w B : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 2/3) (hw : 0 ≤ w) (hw' : w ≤ 1/3)
    (hB : B ≤ LeanSuite.FKSFourLeaf.envelope u w-u^2/4) :
    B ≤ (1/3-w)*(2*w) := by
  by_cases H : w ≤ 1/160
  · have hh := LeanSuite.FKSFourLeaf.two_leaves_overlap u w hu hu' hw
    have hcoeff : 1/3+3/13 ≤ 2*(1/3-w) := by linarith only [H]
    have hp := mul_le_mul_of_nonneg_right hcoeff hw
    nlinarith only [hB,hh,hp]
  · have hh := star_residual_four u w B hu' hB
    have hbound : (1:ℝ)/160 ≤ 2*w := by linarith only [H]
    have hp := mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hw')
    exact hh.trans (by simpa [div_eq_mul_inv] using hp)

/-- At four leaves, the original rank-credit bound (D' ≥ 3u/5) for all
covering ranks at least four pays the entire residual. -/
theorem star_residual_four_cover_ranks (u w B D : ℝ)
    (hu : u ≤ 2/3) (hw : w ≤ 1/3) (hD : 0 ≤ D) (hDu : (3/5)*u ≤ D)
    (hB : B ≤ LeanSuite.FKSFourLeaf.envelope u w-u^2/4) :
    B ≤ (1/3-w)*D := by
  by_cases H : u ≤ 1/3
  · have hh := LeanSuite.FKSFourLeaf.low_u u w H
    exact (show B ≤ 0 by linarith only [hB,hh]).trans (mul_nonneg (sub_nonneg.mpr hw) hD)
  · have hh := star_residual_four u w B hu hB
    have hbound : (1:ℝ)/160 ≤ D := by linarith only [H,hDu]
    have hp := mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hw)
    exact hh.trans (by simpa [div_eq_mul_inv] using hp)

#print axioms star_residual_large
#print axioms star_residual_variance

end
end FKS
