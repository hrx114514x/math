import Suite.FranklV22YZEarlyTangent
import Suite.FranklV22ShiftRatLog

namespace FranklV22YZLateBinomialInitialSlope
open Real Set

theorem log_mean_bound {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    (1-x)/(-log x)≤(1+x)/2 := by
  let F := fun u : ℝ=> -log u-2*(1-u)/(1+u)
  have d (u : ℝ) (U : u∈Icc x 1) :
      HasDerivAt F (-(u-1)^2/(u*(1+u)^2)) u := by
    have P : 0<u := hx.1.trans_le U.1
    have H : 0<1+u := by linarith
    have L := (hasDerivAt_log P.ne').neg
    have A := ((hasDerivAt_const u 1).sub (hasDerivAt_id u)).const_mul 2
    have B := (hasDerivAt_const u 1).add (hasDerivAt_id u)
    have S := L.sub (A.div B H.ne')
    convert S using 1
    simp only [id_eq,zero_add,zero_sub]
    field_simp [P.ne',H.ne']
    ring
  have A : AntitoneOn F (Icc x 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun u hu=>(d u hu).continuousAt.continuousWithinAt
    · exact fun u hu=>(d u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have U := interior_subset hu
      rw [(d u U).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (mul_nonneg (hx.1.le.trans U.1) (sq_nonneg _))
  have Z := A ⟨le_rfl,hx.2.le⟩ ⟨hx.2.le,le_rfl⟩ hx.2.le
  have F1 : F 1=0 := by norm_num [F,log_one]
  rw [F1] at Z
  have Z' : 2*(1-x)/(1+x)≤-log x := by apply sub_nonneg.mp; exact Z
  have ltD : 0<1+x := by linarith [hx.1]
  have V := (div_le_iff₀ ltD).1 Z'
  apply (div_le_iff₀ (neg_pos.mpr (log_neg hx.1 hx.2))).2
  linarith only [V]

noncomputable def j1 (m : ℝ) :=
  (1+m+2*m^2)*log (1+m)+(1-m)*log (1-m)-2*m^2
noncomputable def j1d (m : ℝ) :=
  (1+4*m)*log (1+m)-log (1-m)+2*m^2/(1+m)-4*m
noncomputable def j1dd (m : ℝ) :=
  4*log (1+m)-3/(1+m)+1/(1-m)+2*m*(2+m)/(1+m)^2

private theorem j1_deriv {m : ℝ} (H : m∈Icc (0.60:ℝ) 1) (hm : m<1) :
    HasDerivAt j1 (j1d m) m := by
  have P : 0<1+m := by linarith [H.1]
  have N : 0<1-m := sub_pos.mpr hm
  have u := (hasDerivAt_const m 1).add (hasDerivAt_id m)
  have v := (hasDerivAt_const m 1).sub (hasDerivAt_id m)
  have S := ((hasDerivAt_id m).pow 2).const_mul 2
  have A := ((u.add S).mul (u.log P.ne')).add (v.mul (v.log N.ne'))
  have B := A.sub S
  convert B using 1
  unfold j1d
  norm_num
  field_simp [P.ne',N.ne']
  ring

private theorem j1d_deriv {m : ℝ} (H : m∈Icc (0.60:ℝ) 1) (hm : m<1) :
    HasDerivAt j1d (j1dd m) m := by
  have P : 0<1+m := by linarith [H.1]
  have N : 0<1-m := sub_pos.mpr hm
  have up := (hasDerivAt_const m 1).add (hasDerivAt_id m)
  have dn := (hasDerivAt_const m 1).sub (hasDerivAt_id m)
  have A := (((hasDerivAt_const m 1).add ((hasDerivAt_id m).const_mul 4)).mul (up.log P.ne')).sub (dn.log N.ne')
  have B := (((hasDerivAt_id m).pow 2).const_mul 2).div up P.ne'
  have DD := (A.add B).sub ((hasDerivAt_id m).const_mul 4)
  convert DD using 1
  unfold j1dd
  norm_num
  field_simp [P.ne',N.ne']
  ring

private theorem j1dd_positive {m : ℝ} (H : m∈Icc (0.60:ℝ) 1) (hm : m<1) :
    0<j1dd m := by
  have P : 0<1+m := by linarith [H.1]
  have N : 0<1-m := sub_pos.mpr hm
  have R : (3:ℝ)/(1+m)<1/(1-m) := by apply (div_lt_div_iff₀ P N).2; linarith [H.1]
  have A : 0≤4*log (1+m) := mul_nonneg (by norm_num) (log_nonneg (by linarith [H.1]))
  have B : 0≤2*m*(2+m)/(1+m)^2 := div_nonneg (by nlinarith [H.1,sq_nonneg m]) (sq_nonneg _)
  unfold j1dd
  linarith only [R,A,B]

private theorem j1_base : 0<j1 (0.60:ℝ) ∧ 0<j1d (0.60:ℝ) := by
  have L := FranklV22ShiftRatLog.directed_log (1.6:ℚ) (by native_decide) (by native_decide)
  have R := FranklV22ShiftRatLog.directed_log (0.4:ℚ) (by native_decide) (by native_decide)
  have L' : ((0.4699:ℚ):ℝ)<(FranklV22ShiftRatLog.lower (1.6:ℚ):ℝ) :=
    Rat.cast_lt.mpr (by native_decide)
  have R0 : ((-0.917:ℚ):ℝ)<(FranklV22ShiftRatLog.lower (0.4:ℚ):ℝ) :=
    Rat.cast_lt.mpr (by native_decide)
  have R1 : (FranklV22ShiftRatLog.upper (0.4:ℚ):ℝ)<((-0.90:ℚ):ℝ) :=
    Rat.cast_lt.mpr (by native_decide)
  have L1 := L'.trans_le L.1
  have Rl := R0.trans_le R.1
  have Rh := R.2.trans_lt R1
  push_cast at L1 Rl Rh
  have E : (1:ℝ)+0.60=1.6 := by norm_num
  have F : (1:ℝ)-0.60=0.4 := by norm_num
  constructor
  · unfold j1
    rw [E,F]
    linarith only [L1,Rl]
  · unfold j1d
    rw [E,F]
    linarith only [L1,Rh]

theorem actual_initial_slope_aux_positive {m : ℝ} (M : 0.60≤m) (M1 : m<1) : 0<j1 m := by
  have Q (z : ℝ) (hy : z∈Icc (0.60:ℝ) m) : z∈Icc (0.60:ℝ) 1 := ⟨hy.1,hy.2.trans M1.le⟩
  have D : MonotoneOn j1d (Icc (0.60:ℝ) m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro z Z
      exact (j1d_deriv (Q z Z) (Z.2.trans_lt M1)).continuousAt.continuousWithinAt
    · intro z Z
      have H := interior_subset Z
      exact (j1d_deriv (Q z H) (H.2.trans_lt M1)).differentiableAt.differentiableWithinAt
    · intro z Z
      have H := interior_subset Z
      rw [(j1d_deriv (Q z H) (H.2.trans_lt M1)).deriv]
      exact (j1dd_positive (Q z H) (H.2.trans_lt M1)).le
  have S : MonotoneOn j1 (Icc (0.60:ℝ) m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro z Z
      exact (j1_deriv (Q z Z) (Z.2.trans_lt M1)).continuousAt.continuousWithinAt
    · intro z Z
      have H := interior_subset Z
      exact (j1_deriv (Q z H) (H.2.trans_lt M1)).differentiableAt.differentiableWithinAt
    · intro z Z
      have H := interior_subset Z
      rw [(j1_deriv (Q z H) (H.2.trans_lt M1)).deriv]
      exact j1_base.2.le.trans (D ⟨le_rfl,M⟩ H H.1)
  exact j1_base.1.trans_le (S ⟨le_rfl,M⟩ ⟨M,le_rfl⟩ M)

end FranklV22YZLateBinomialInitialSlope
#print axioms FranklV22YZLateBinomialInitialSlope.actual_initial_slope_aux_positive
