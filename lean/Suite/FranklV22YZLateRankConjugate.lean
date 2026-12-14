import Suite.FranklV22YZEarlyTangent

namespace FranklV22YZLateRankConjugate
open Real Set FranklV10MaskedConstants FranklV10MaskedCurvature
noncomputable section

private def s : ℝ := 0.6112
private def θ : ℝ := ((1/2:ℝ)-s*s)/(s-s*s)-0.014
private def r : ℝ := 1-θ
private def y (v : ℝ) := s*s+v
private def u (v : ℝ) := θ*s+r*y v
private def far : ℝ := s*(1-s)
private def near : ℝ := 0.0062
private def C : ℝ := 2.315
private def κ : ℝ := 0.014
private def L : ℝ := 2.12392

private theorem rpos : 0<r := by norm_num [r,θ,s]
private theorem θpos : 0<θ := by norm_num [θ,s]
private theorem near_pos : 0<near := by norm_num [near]
private theorem near_le_far : near≤far := by norm_num [near,far,s]
private theorem near_slope : κ≤C*near := by norm_num [κ,C,near]

noncomputable def k : ℝ := entropySlope (y 0)-entropySlope (u 0)
/-- Literal j_theta(s,v)/r at the original B.5 reference. -/
noncomputable def adjustedRank (v : ℝ) :=
  (bitEntropy (u v)-bitEntropy (u 0))/r-(bitEntropy (y v)-bitEntropy (y 0))+k*v
noncomputable def slope (v : ℝ) := entropySlope (u v)-entropySlope (y v)+k
noncomputable def curv (v : ℝ) := 1/(y v*(1-y v))-r/(u v*(1-u v))

private theorem y_range {v : ℝ} (hv : v∈Icc 0 far) : y v∈Ioo (0:ℝ) 1 := by
  have U : y v≤s := by dsimp [y,far] at hv ⊢; nlinarith [hv.2]
  exact ⟨by unfold y; nlinarith [hv.1,show s*s>0 by norm_num [s]],by linarith [show s<1 by norm_num [s]]⟩

private theorem u_range {v : ℝ} (hv : v∈Icc 0 far) : u v∈Ioo (0:ℝ) 1 := by
  have Y := y_range hv
  have S : s∈Ioo (0:ℝ) 1 := by norm_num [s]
  have E : 1-u v=θ*(1-s)+r*(1-y v) := by unfold u r; ring
  refine ⟨add_pos (mul_pos θpos S.1) (mul_pos rpos Y.1),?_⟩
  apply sub_pos.mp
  rw [E]
  exact add_pos (mul_pos θpos (sub_pos.mpr S.2)) (mul_pos rpos (sub_pos.mpr Y.2))

private theorem y_deriv (v : ℝ) : HasDerivAt y 1 v := by
  simpa only [y,zero_add] using (hasDerivAt_const v (s*s)).add (hasDerivAt_id v)
private theorem u_deriv (v : ℝ) : HasDerivAt u r v := by
  simpa only [u,mul_one,zero_add] using (hasDerivAt_const v (θ*s)).add ((y_deriv v).const_mul r)

theorem adjustedRank_deriv {v : ℝ} (hv : v∈Icc 0 far) : HasDerivAt adjustedRank (slope v) v := by
  have U := u_range hv
  have Y := y_range hv
  have A := ((bitEntropy_deriv U.1 U.2).comp v (u_deriv v)).sub
    (hasDerivAt_const v (bitEntropy (u 0)))
  have B := ((bitEntropy_deriv Y.1 Y.2).comp v (y_deriv v)).sub
    (hasDerivAt_const v (bitEntropy (y 0)))
  have H := ((A.div_const r).sub B).add ((hasDerivAt_id v).const_mul k)
  convert H using 1
  simp only [slope,mul_one,sub_zero]
  field_simp [rpos.ne']

theorem slope_deriv {v : ℝ} (hv : v∈Icc 0 far) : HasDerivAt slope (curv v) v := by
  have U := u_range hv
  have Y := y_range hv
  have A := (entropySlope_deriv U.1 U.2).comp v (u_deriv v)
  have B := (entropySlope_deriv Y.1 Y.2).comp v (y_deriv v)
  have H := (A.sub B).add (hasDerivAt_const v k)
  convert H using 1
  unfold curv
  ring

private theorem curvature_positive {v : ℝ} (hv : v∈Icc 0 far) : 0≤curv v := by
  have Y := y_range hv
  have U := u_range hv
  have S : s∈Ioo (0:ℝ) 1 := by norm_num [s]
  have hp : r*(y v*(1-y v))≤u v*(1-u v) := by
    have E : u v*(1-u v)-r*(y v*(1-y v)) =
      θ*s*(1-s)+θ*r*(s-y v)^2 := by unfold u r; ring
    apply sub_nonneg.mp
    rw [E]
    exact add_nonneg (mul_nonneg (mul_nonneg θpos.le S.1.le) (sub_nonneg.mpr S.2.le))
      (mul_nonneg (mul_nonneg θpos.le rpos.le) (sq_nonneg _))
  unfold curv
  apply sub_nonneg.mpr
  exact (div_le_div_iff₀ (mul_pos U.1 (sub_pos.mpr U.2)) (mul_pos Y.1 (sub_pos.mpr Y.2))).2 (by simpa using hp)

private theorem local_strong_curvature {v : ℝ} (hv : v∈Icc 0 near) : C≤curv v := by
  have W : v∈Icc 0 far := ⟨hv.1,hv.2.trans near_le_far⟩
  have Y := y_range W
  have U := u_range W
  have yhi : y v≤0.38 := by unfold y; norm_num [s,near] at *; linarith [hv.2]
  have ulo : 0.4966≤u v := by
    have h := mul_nonneg rpos.le hv.1
    have ht : (0.4966:ℝ)≤θ*s+r*(s*s) := by norm_num [θ,r,s]
    unfold u y
    nlinarith only [ht,h]
  have uhi : u v≤0.5 := by
    have h := mul_le_mul_of_nonneg_left hv.2 rpos.le
    have ht : θ*s+r*(s*s+near)≤(0.5:ℝ) := by norm_num [θ,r,s,near]
    unfold u y
    linarith only [ht,h]
  have ywide : y v*(1-y v)≤0.2356 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr yhi) (show 0≤1-y v-0.38 by linarith)]
  have uwide : (0.24998:ℝ)≤u v*(1-u v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ulo) (show 0≤1-u v-0.4966 by linarith)]
  have Am := div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num)
    (mul_pos Y.1 (sub_pos.mpr Y.2)) ywide
  have Bm := div_le_div_of_nonneg_left rpos.le (by norm_num : (0:ℝ)<0.24998) uwide
  have Br : r/0.24998≤(0.482:ℝ)/0.24998 :=
    div_le_div_of_nonneg_right (by norm_num [r,θ,s]) (by norm_num)
  have Final : C≤(1:ℝ)/0.2356-0.482/0.24998 := by norm_num [C]
  exact Final.trans (sub_le_sub Am (Bm.trans Br))

private theorem mono_from_deriv {F F' : ℝ→ℝ} {a b : ℝ} (hab : a≤b)
    (H : ∀ x∈Icc a b, HasDerivAt F (F' x) x) (N : ∀ x∈Icc a b,0≤F' x) :
    F a≤F b := by
  have M : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx=>(H x hx).continuousAt.continuousWithinAt
    · exact fun x hx=>(H x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(H x (interior_subset hx)).deriv]
      exact N x (interior_subset hx)
  exact M ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

private theorem slope_zero : slope 0=0 := by unfold slope k; ring
private theorem rank_zero : adjustedRank 0=0 := by simp [adjustedRank]

private theorem slope_lower {v : ℝ} (hv : v∈Icc 0 near) : C*v≤slope v := by
  have H (x : ℝ) (hx : x∈Icc 0 v) :
      HasDerivAt (fun z=>slope z-C*z) (curv x-C) x := by
    simpa only [mul_one] using
      (slope_deriv ⟨hx.1,hx.2.trans (hv.2.trans near_le_far)⟩).sub ((hasDerivAt_id x).const_mul C)
  have M := mono_from_deriv hv.1 H (fun x hx=>sub_nonneg.mpr
    (local_strong_curvature ⟨hx.1,hx.2.trans hv.2⟩))
  rw [slope_zero] at M
  linarith

private theorem rank_near_quad {v : ℝ} (hv : v∈Icc 0 near) :
    C*v^2/2≤adjustedRank v := by
  have H (x : ℝ) (hx : x∈Icc 0 v) :
      HasDerivAt (fun z=>adjustedRank z-C*z^2/2) (slope x-C*x) x := by
    have T := (adjustedRank_deriv ⟨hx.1,hx.2.trans (hv.2.trans near_le_far)⟩).sub
      ((((hasDerivAt_id x).pow 2).const_mul C).div_const 2)
    convert T using 1
    simp only [id_eq]
    ring
  have M := mono_from_deriv hv.1 H (fun x hx=>sub_nonneg.mpr
    (slope_lower ⟨hx.1,hx.2.trans hv.2⟩))
  rw [rank_zero] at M
  linarith

private theorem tangent_majorant_from_near {v : ℝ} (hd : near≤v) (hv : v≤far) :
    κ*v-adjustedRank v≤κ*near-adjustedRank near := by
  have S (x : ℝ) (h : x∈Icc near v) : κ≤slope x := by
    have Z := mono_from_deriv h.1
      (fun y hy=>slope_deriv ⟨near_pos.le.trans hy.1,hy.2.trans (h.2.trans hv)⟩)
      (fun y hy=>curvature_positive ⟨near_pos.le.trans hy.1,hy.2.trans (h.2.trans hv)⟩)
    exact near_slope.trans ((slope_lower ⟨near_pos.le,le_rfl⟩).trans Z)
  have H (x : ℝ) (hx : x∈Icc near v) :
      HasDerivAt (fun z=>adjustedRank z-κ*z) (slope x-κ) x := by
    simpa only [mul_one] using (adjustedRank_deriv ⟨near_pos.le.trans hx.1,hx.2.trans hv⟩).sub
      ((hasDerivAt_id x).const_mul κ)
  have D := mono_from_deriv hd H (fun x hx=>sub_nonneg.mpr (S x hx))
  linarith

private theorem common_envelope {x : ℝ} (hx : x∈Icc 0 near) :
    κ*x-adjustedRank x≤κ^2/(2*C) := by
  have K : 0<C := by norm_num [C]
  have P := rank_near_quad hx
  have Q := sq_nonneg (x-κ/C)
  have Q' := mul_nonneg (show 0<C/2 by linarith).le Q
  have E : C/2*(x-κ/C)^2=C*x^2/2-κ*x+κ^2/(2*C) := by field_simp [K.ne'] <;> ring
  rw [E] at Q'
  linarith

theorem actual_rank_uniform_conjugate (v : ℝ) (hv : v∈Icc 0 far) :
    κ*v-adjustedRank v≤κ^2/(2*C) := by
  rcases le_total v near with h|h
  · exact common_envelope ⟨hv.1,h⟩
  · exact (tangent_majorant_from_near h hv.2).trans (common_envelope ⟨near_pos.le,le_rfl⟩)

theorem original_rank_conjugate_cap_00009 (v : ℝ) (hv : v∈Icc 0 (0.6112*(1-0.6112))) :
    2.12392*(0.014*v-adjustedRank v)<0.00009 := by
  have Lp : 0≤L := by norm_num [L]
  have H := mul_le_mul_of_nonneg_left (actual_rank_uniform_conjugate v hv) Lp
  exact H.trans_lt (by norm_num [L,κ,C])

end
end FranklV22YZLateRankConjugate
#print axioms FranklV22YZLateRankConjugate.original_rank_conjugate_cap_00009
