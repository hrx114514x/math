import Suite.FranklV22YZEarlyTangent
import Mathlib.Analysis.Convex.Deriv

namespace FranklV22YZLateRankMeanMonotone
open Real Set FranklV10MaskedConstants FranklV10MaskedCurvature

private theorem sign_first {m : ℝ} (h : 1/2≤m) (H : m^2≤1/2) :
    (1/4:ℝ)≤2*m^2*(1-m) := by
  have A : 0≤2*m-1 := by linarith
  have B : 0≤-4*m^2+2*m+1 := by linarith
  nlinarith [mul_nonneg A B]

private theorem rank_cross_num {m y r : ℝ}
    (h : 1/2≤m) (h1 : m≤1) (hy : m^2≤y) (hr : 0≤r) :
    y*(1-y)≤2*m^2*(1-m)+2*m*r*(m-y)^2 := by
  have r0 := mul_nonneg (mul_nonneg (show 0≤2*m by linarith) hr) (sq_nonneg (m-y))
  rcases le_total (m^2) (1/2:ℝ) with H|H
  · have F := sign_first h H
    have Y : y*(1-y)≤1/4 := by nlinarith [sq_nonneg (y-1/2)]
    linarith
  · have A : y*(1-y)≤m^2*(1-m^2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0≤y+m^2-1 by linarith)]
    have B : m^2*(1-m^2)≤2*m^2*(1-m) := by
      nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg (1-m))]
    linarith

private def yy (v m : ℝ) := m^2+v
private def zz (θ v m : ℝ) := θ*m+(1-θ)*yy v m
noncomputable def ms (θ v m : ℝ) := entropySlope (zz θ v m)-entropySlope (yy v m)

private theorem y_state {m v : ℝ} (M : m∈Ioo (0:ℝ) 1) (V : 0≤v)
    (V' : v≤m*(1-m)) : yy v m∈Ioo (0:ℝ) 1 := by
  unfold yy
  refine ⟨add_pos_of_pos_of_nonneg (sq_pos_of_pos M.1) V,?_⟩
  have H : m^2+v≤m := by nlinarith
  exact H.trans_lt M.2

private theorem z_state {m v θ : ℝ} (M : m∈Ioo (0:ℝ) 1) (V : 0≤v) (V' : v≤m*(1-m))
    (T : θ∈Ioo (0:ℝ) 1) : zz θ v m∈Ioo (0:ℝ) 1 := by
  have Y := y_state M V V'
  have R : 0<1-θ := sub_pos.mpr T.2
  constructor
  · exact add_pos (mul_pos T.1 M.1) (mul_pos R Y.1)
  · apply sub_pos.mp
    have E : 1-zz θ v m=θ*(1-m)+(1-θ)*(1-yy v m) := by unfold zz; ring
    rw [E]
    exact add_pos (mul_pos T.1 (sub_pos.mpr M.2)) (mul_pos R (sub_pos.mpr Y.2))

private theorem yy_deriv (v m : ℝ) : HasDerivAt (yy v) (2*m) m := by
  convert ((hasDerivAt_id m).pow 2).add_const v using 1 <;> norm_num [yy]

private theorem zz_deriv (θ v m : ℝ) :
    HasDerivAt (zz θ v) (θ+2*(1-θ)*m) m := by
  have H := ((hasDerivAt_id m).const_mul θ).add ((yy_deriv v m).const_mul (1-θ))
  convert H using 1
  ring

theorem slope_in_mean_derivative {m v θ : ℝ} (M : m∈Ioo (0:ℝ) 1) (V : 0≤v)
    (V' : v≤m*(1-m)) (T : θ∈Ioo (0:ℝ) 1) :
    HasDerivAt (ms θ v)
      (2*m/(yy v m*(1-yy v m))-(θ+2*(1-θ)*m)/(zz θ v m*(1-zz θ v m))) m := by
  have Y := y_state M V V'
  have Z := z_state M V V' T
  have A := (entropySlope_deriv Z.1 Z.2).comp m (zz_deriv θ v m)
  have B := (entropySlope_deriv Y.1 Y.2).comp m (yy_deriv v m)
  convert A.sub B using 1
  ring

theorem slope_in_mean_derivative_nonnegative {m v θ : ℝ} (M : m∈Ioo (0:ℝ) 1)
    (hM : 1/2≤m) (V : 0≤v) (V' : v≤m*(1-m)) (T : θ∈Ioo (0:ℝ) 1) :
    0≤2*m/(yy v m*(1-yy v m))-(θ+2*(1-θ)*m)/(zz θ v m*(1-zz θ v m)) := by
  let y := yy v m
  let z := zz θ v m
  let r := 1-θ
  have Y := y_state M V V'
  have Z := z_state M V V' T
  have r0 : 0≤r := sub_nonneg.mpr T.2.le
  have C := rank_cross_num hM M.2.le (show m^2≤y by dsimp [y,yy]; linarith) r0
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ (mul_pos Z.1 (sub_pos.mpr Z.2)) (mul_pos Y.1 (sub_pos.mpr Y.2))).2
  change (θ+2*r*m)*(y*(1-y))≤(2*m)*(z*(1-z))
  have E : 2*m*(z*(1-z))-(θ+2*r*m)*(y*(1-y)) =
      θ*(2*m^2*(1-m)+2*m*r*(m-y)^2-y*(1-y)) := by
    unfold z zz r y
    ring
  apply sub_nonneg.mp
  rw [E]
  exact mul_nonneg T.1.le (sub_nonneg.mpr C)

theorem actual_rank_slope_increases_with_mean {θ s m v : ℝ}
    (T : θ∈Ioo (0:ℝ) 1) (S : 1/2≤s) (hm : s≤m) (hm1 : m<1)
    (V : 0≤v) (V' : v≤m*(1-m)) :
    ms θ v s≤ms θ v m := by
  have feasible (z : ℝ) (zI : z∈Icc s m) : v≤z*(1-z) := by
    apply V'.trans
    have zM : 1/2≤z := S.trans zI.1
    nlinarith [mul_nonneg (sub_nonneg.mpr zI.2) (show 0≤m+z-1 by linarith [hm,zM])]
  have M (z : ℝ) (hz : z∈Icc s m) : z∈Ioo (0:ℝ) 1 :=
    ⟨by linarith [hz.1],hz.2.trans_lt hm1⟩
  have monot : MonotoneOn (ms θ v) (Icc s m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro z hz
      exact (slope_in_mean_derivative (M z hz) V (feasible z hz) T).continuousAt.continuousWithinAt
    · intro z hz
      have H := interior_subset hz
      exact (slope_in_mean_derivative (M z H) V (feasible z H) T).differentiableAt.differentiableWithinAt
    · intro z hz
      have H := interior_subset hz
      rw [(slope_in_mean_derivative (M z H) V (feasible z H) T).deriv]
      exact slope_in_mean_derivative_nonnegative (M z H) (S.trans H.1) V (feasible z H) T
  exact monot ⟨le_rfl,hm⟩ ⟨hm,le_rfl⟩ hm

noncomputable def normRank (θ s v m : ℝ) :=
  (bitEntropy (zz θ v m)-bitEntropy (zz θ 0 m))/(1-θ)-
    (bitEntropy (yy v m)-bitEntropy (yy 0 m))-ms θ 0 s*v

private theorem normRank_deriv {θ s v m : ℝ}
    (T : θ∈Ioo (0:ℝ) 1) (M : m∈Ioo (0:ℝ) 1) (V : 0≤v)
    (F : v≤m*(1-m)) :
    HasDerivAt (fun z=>normRank θ s z m) (ms θ v m-ms θ 0 s) v := by
  have Z := z_state M V F T
  have Y := y_state M V F
  have hv : HasDerivAt (fun z=>yy z m) 1 v := by
    simpa only [yy,zero_add] using (hasDerivAt_const v (m^2)).add (hasDerivAt_id v)
  have hz : HasDerivAt (fun z=>zz θ z m) (1-θ) v := by
    simpa only [zz,zero_add,mul_one] using (hasDerivAt_const v (θ*m)).add (hv.const_mul (1-θ))
  have A := ((bitEntropy_deriv Z.1 Z.2).comp v hz).sub (hasDerivAt_const v (bitEntropy (zz θ 0 m)))
  have B := ((bitEntropy_deriv Y.1 Y.2).comp v hv).sub (hasDerivAt_const v (bitEntropy (yy 0 m)))
  have H := ((A.div_const (1-θ)).sub B).sub ((hasDerivAt_id v).const_mul (ms θ 0 s))
  convert H using 1
  simp only [ms,mul_one,sub_zero]
  field_simp [show 1-θ≠0 by linarith [T.2]]

theorem literal_rank_not_smaller_than_reference {θ s m v : ℝ}
    (T : θ∈Ioo (0:ℝ) 1) (S : 1/2≤s) (M : s≤m) (M1 : m<1)
    (V : 0≤v) (VF : v≤m*(1-m)) :
    normRank θ s v s≤normRank θ s v m := by
  have sI : s∈Ioo (0:ℝ) 1 := ⟨by linarith,M.trans_lt M1⟩
  have mI : m∈Ioo (0:ℝ) 1 := ⟨sI.1.trans_le M,M1⟩
  have X : m*(1-m)≤s*(1-s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr M) (show 0≤m+s-1 by linarith)]
  let f := fun z=>normRank θ s z m-normRank θ s z s
  have D (z : ℝ) (hz : z∈Icc 0 v) : HasDerivAt f (ms θ z m-ms θ z s) z := by
    have F := hz.2.trans VF
    have A := (normRank_deriv (s:=s) T mI hz.1 F).sub
      (normRank_deriv (s:=s) T sI hz.1 (F.trans X))
    convert A using 1
    ring
  have M' : MonotoneOn f (Icc 0 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z hz=>(D z hz).continuousAt.continuousWithinAt
    · exact fun z hz=>(D z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have H := interior_subset hz
      rw [(D z H).deriv]
      exact sub_nonneg.mpr (actual_rank_slope_increases_with_mean T S M M1 H.1 (H.2.trans VF))
  have H := M' (show (0:ℝ)∈Icc 0 v from ⟨le_rfl,V⟩) (show v∈Icc 0 v from ⟨V,le_rfl⟩) V
  dsimp only [f,normRank] at H ⊢
  simp only [sub_self,zero_div,mul_zero] at H
  linarith only [H]
end FranklV22YZLateRankMeanMonotone
#print axioms FranklV22YZLateRankMeanMonotone.actual_rank_slope_increases_with_mean

#print axioms FranklV22YZLateRankMeanMonotone.literal_rank_not_smaller_than_reference
