import Suite.FranklV22YZB19BranchJoin
import Suite.FranklV22YZB18CountConvexity
namespace FranklV22YZB39Barrier
open Real Set
open FranklV10MaskedCurvature (entropySlope entropySlope_deriv)
open FranklV22YZB18CountConvexity
open FranklV22YZB18SlopePrice (Da)
open FranklV22YZB19ActualCalibrationWindow (sourceA_lower)
open FranklV22YZEarlyRawTransfer (sourceA)
open FranklV22YZB18LiteralIdentity (K0 W)
open FranklV22YZLateB18CountInterface (edge)
open FranklV22YZB19BranchJoin
open FranklV22YZB18SlopePrice (edgeD edgeD_mono)
open FranklV22YZB18ActualCountEnvelope (φ actual_count_envelope_attained)
open FranklV22YZB19UnconstrainedConcavity (unφ)

def z (a p v : ℝ) := p+a*(1-p)*v
noncomputable def F (p v : ℝ) :=
  0.03*(1/4)*entropySlope (z (1/4) p v)+
  0.97*(1/8)*entropySlope (z (1/8) p v)-sourceA*entropySlope v

theorem legal_z {a p v : ℝ} (A : a∈Ioo (0:ℝ) 1) (P : p∈Ico (0:ℝ) 1)
    (V : v∈Ioo (0:ℝ) 1) : z a p v∈Ioo (0:ℝ) 1 := by
  have T : (1-p)*v∈Ioo (0:ℝ) (1-p) :=
    ⟨mul_pos (sub_pos.mpr P.2) V.1,
      mul_lt_of_lt_one_right (sub_pos.mpr P.2) V.2⟩
  simpa [z,pt,mul_assoc] using pt_legal P A T

theorem F_eq_count_slope {p v ell : ℝ} (P : p∈Ico (0:ℝ) 1) (V : v∈Ioo (0:ℝ) 1) :
    deriv (W ell p) ((1-p)*v)=F p v-ell := by
  have T : (1-p)*v∈Ioo (0:ℝ) (1-p) :=
    ⟨mul_pos (sub_pos.mpr P.2) V.1,mul_lt_of_lt_one_right (sub_pos.mpr P.2) V.2⟩
  rw [(W_first P T).deriv]
  unfold first F pt z vv
  rw [show (1-p)*v/(1-p)=v by field_simp [(sub_pos.mpr P.2).ne']]
  ring_nf

theorem zden_lower {a p v : ℝ} (A : a∈Icc (0:ℝ) (1/4))
    (P : p∈Icc (0:ℝ) 0.49) (V : v∈Icc (0:ℝ) 1) :
    a*v≤(1-p)*z a p v := by
  have B : a*v≤(1/4:ℝ) := (mul_le_of_le_one_right A.1 V.2).trans A.2
  have C := mul_le_mul_of_nonneg_right B (show 0≤2-p by linarith [P.2])
  have D : a*v*(2-p)≤1-p := by linarith only [C,P.1,P.2]
  have E := mul_nonneg P.1 (sub_nonneg.mpr D)
  unfold z
  nlinarith only [E]

noncomputable def partialP (p v : ℝ) :=
  -(0.03*(1/4)/((1-p)*z (1/4) p v)+0.97*(1/8)/((1-p)*z (1/8) p v))

theorem partialP_lower {p v : ℝ} (P : p∈Icc (0:ℝ) 0.49) (V : v∈Ioo (0:ℝ) 1) :
    -(1/v)≤partialP p v := by
  have T : p∈Ico (0:ℝ) 1 := ⟨P.1,by linarith [P.2]⟩
  have H (a : ℝ) (A : a∈Ioc (0:ℝ) (1/4)) :
      a/((1-p)*z a p v)≤1/v := by
    have Z := legal_z ⟨A.1,by linarith [A.2]⟩ T V
    apply (div_le_div_iff₀ (mul_pos (sub_pos.mpr T.2) Z.1) V.1).mpr
    simpa only [one_mul] using zden_lower ⟨A.1.le,A.2⟩ P ⟨V.1.le,V.2.le⟩
  have A := mul_le_mul_of_nonneg_left (H (1/4) (by norm_num)) (show (0:ℝ)≤0.03 by norm_num)
  have B := mul_le_mul_of_nonneg_left (H (1/8) (by norm_num)) (show (0:ℝ)≤0.97 by norm_num)
  unfold partialP
  rw [mul_div_assoc,mul_div_assoc]
  linarith only [A,B]

theorem edge_v_upper {u : ℝ} (U : u∈Icc (0:ℝ) 1) :
    2*u/(1+u)≤u^2+0.5 := by
  have D : 2*u/(1+u)≤2*u-u^2 := by
    apply (div_le_iff₀ (by linarith [U.1] : 0<1+u)).mpr
    nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr U.2)]
  linarith only [D,show 2*u-u^2≤u^2+0.5 by nlinarith only [sq_nonneg (u-0.5)]]


noncomputable def alongD (p v : ℝ) := (1-p)*second p ((1-p)*v)+partialP p v

theorem channel_along_derivative {a p v0 : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (P : p∈Ico (0:ℝ) 1) (V : v0+p∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun u=>a*entropySlope (z a u (v0+u)))
      (-(1-p)*(a^2/(z a p (v0+p)*(1-z a p (v0+p)))) -
       a/((1-p)*z a p (v0+p))) p := by
  have Z := legal_z A P V
  have L : HasDerivAt (fun u=>z a u (v0+u)) (1-a*(v0+p)+a*(1-p)) p := by
    have D := (hasDerivAt_id p).add ((((hasDerivAt_id p).const_sub (1:ℝ)).const_mul a).mul
      ((hasDerivAt_id p).const_add v0))
    convert D using 1
    simp only [id_eq,z]
    ring
  have H := ((entropySlope_deriv Z.1 Z.2).comp p L).const_mul a
  convert H using 1
  have E : 1-z a p (v0+p)=(1-p)*(1-a*(v0+p)) := by unfold z; ring
  have E' : 1-a*(v0+p)≠0 := (sub_pos.mpr (mul_lt_of_lt_one_right A.1 V.2 |>.trans A.2)).ne'
  rw [E]
  field_simp [Z.1.ne',(sub_pos.mpr P.2).ne',E']
  <;> ring

theorem actual_barrier_derivative {p v0 : ℝ} (P : p∈Ico (0:ℝ) 1)
    (V : v0+p∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun u=>F u (v0+u)) (alongD p (v0+p)) p := by
  have A := (channel_along_derivative (v0:=v0) (a:=1/4) (by norm_num) P V).const_mul (0.03:ℝ)
  have B := (channel_along_derivative (v0:=v0) (a:=1/8) (by norm_num) P V).const_mul (0.97:ℝ)
  have C := ((entropySlope_deriv V.1 V.2).comp p ((hasDerivAt_id p).const_add v0)).const_mul sourceA
  convert (A.add B).sub C using 1
  · funext x
    dsimp [F]
    ring
  · simp only [alongD,second,partialP,pt,vv]
    rw [show (1-p)*(v0+p)/(1-p)=v0+p by field_simp [(sub_pos.mpr P.2).ne']]
    have Z4 : p+1/4*((1-p)*(v0+p))=z (1/4) p (v0+p) := by unfold z; ring
    have Z8 : p+1/8*((1-p)*(v0+p))=z (1/8) p (v0+p) := by unfold z; ring
    simp only [Z4,Z8]
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp [(sub_pos.mpr P.2).ne',V.1.ne',(sub_pos.mpr V.2).ne']
    <;> ring

theorem alongD_nonneg {p v : ℝ} (P : p∈Icc (0:ℝ) 0.49)
    (V : v∈Ioo (0:ℝ) 1) (V61 : (0.61:ℝ)≤v) : 0≤alongD p v := by
  have P' : p∈Ico (0:ℝ) 1 := ⟨P.1,by linarith [P.2]⟩
  have P0 := sub_pos.mpr P'.2
  have T : (1-p)*v∈Ioo (0:ℝ) (1-p) := ⟨mul_pos P0 V.1,
    mul_lt_of_lt_one_right P0 V.2⟩
  have C := (original_W_count_curvature (ell:=0) P' T).2
  change _≤deriv (deriv (W 0 p)) ((1-p)*v) at C
  rw [(W_second P' T).deriv] at C
  unfold vv at C
  rw [show (1-p)*v/(1-p)=v by field_simp [P0.ne']] at C
  have C' := mul_le_mul_of_nonneg_left C P0.le
  have E : (1-p)*(Da/((1-p)*v*(1-v)))=Da/(v*(1-v)) := by
    field_simp [P0.ne',V.1.ne',(sub_pos.mpr V.2).ne']
    <;> ring
  rw [E] at C'
  have PP := partialP_lower P V
  have H : 1/v≤Da/(v*(1-v)) := by
    apply (div_le_div_iff₀ V.1 (mul_pos V.1 (sub_pos.mpr V.2))).mpr
    have Cap : 1-v≤Da := by unfold Da; linarith only [V61,sourceA_lower]
    simpa only [one_mul,mul_comm Da v] using mul_le_mul_of_nonneg_left Cap V.1.le
  unfold alongD
  linarith only [C',PP,H]

theorem barrier_increases {p v0 : ℝ} (P : p∈Icc (0:ℝ) 0.49)
    (V0 : (0.61:ℝ)≤v0) (V1 : v0+p<1) :
    F 0 v0≤F p (v0+p) := by
  have H (u : ℝ) (U : u∈Icc (0:ℝ) p) :
      HasDerivAt (fun t=>F t (v0+t)) (alongD u (v0+u)) u :=
    actual_barrier_derivative ⟨U.1,by linarith [U.2,P.2]⟩
      ⟨by linarith [V0,U.1],by linarith [V1,U.2]⟩
  have M : MonotoneOn (fun t=>F t (v0+t)) (Icc (0:ℝ) p) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun u U=>(H u U).continuousAt.continuousWithinAt
    · rw [interior_Icc]; exact fun u U=>(H u ⟨U.1.le,U.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u U
      rw [(H u ⟨U.1.le,U.2.le⟩).deriv]
      exact alongD_nonneg ⟨U.1.le,U.2.le.trans P.2⟩
        ⟨by linarith [V0,U.1],by linarith [U.2,V1]⟩ (by linarith [V0,U.1])
  simpa only [add_zero] using M ⟨le_rfl,P.1⟩ ⟨P.1,le_rfl⟩ P.1


theorem F_strict_in_v {p : ℝ} (P : p∈Ico (0:ℝ) 1) :
    StrictMonoOn (F p) (Ioo (0:ℝ) 1) := by
  have S : StrictMonoOn (deriv (W 0 p)) (Ioo (0:ℝ) (1-p)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun t T=>(W_second P T).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro t T
      have V := vv_legal P T
      have H := (original_W_count_curvature (ell:=0) P T).2
      have D0 : 0<Da := by unfold Da; linarith only [sourceA_lower]
      exact (div_pos D0 (mul_pos (mul_pos (sub_pos.mpr P.2) V.1) (sub_pos.mpr V.2))).trans_le H
  intro v V u U H
  have P0 := sub_pos.mpr P.2
  have Z (v : ℝ) (V : v∈Ioo (0:ℝ) 1) : (1-p)*v∈Ioo (0:ℝ) (1-p) :=
    ⟨mul_pos P0 V.1,mul_lt_of_lt_one_right P0 V.2⟩
  have L := S (Z v V) (Z u U) (mul_lt_mul_of_pos_left H P0)
  simpa only [F_eq_count_slope P V,F_eq_count_slope P U,sub_zero] using L

theorem F_decreases_from_zero {p v : ℝ} (P : p∈Ico (0:ℝ) 1) (V : v∈Ioo (0:ℝ) 1) :
    F p v≤F 0 v := by
  have S {a b : ℝ} (A : a∈Ioo (0:ℝ) 1) (B : b∈Ioo (0:ℝ) 1) (H : a≤b) :
      entropySlope b≤entropySlope a := by
    unfold entropySlope
    linarith only [log_le_log A.1 H,log_le_log (sub_pos.mpr B.2) (sub_le_sub_left H 1)]
  have C (a : ℝ) (A : a∈Ioo (0:ℝ) 1) : entropySlope (z a p v)≤entropySlope (z a 0 v) := by
    apply S (legal_z A (by norm_num) V) (legal_z A P V)
    unfold z
    have D : 0≤1-a*v := sub_nonneg.mpr ((mul_le_of_le_one_right A.1.le V.2.le).trans A.2.le)
    nlinarith only [mul_nonneg P.1 D]
  unfold F
  linarith only [C (1/4) (by norm_num),C (1/8) (by norm_num)]

theorem actual_optimizer_in_barrier {ell v0 p : ℝ}
    (V0 : v0∈Ioo (0:ℝ) 1) (V61 : (0.61:ℝ)≤v0) (Vell : F 0 v0=ell)
    (L : ell≤(0.80:ℝ)) (P : p∈Ioo (0:ℝ) 1) :
    ∃ t∈Icc (edge p) (1-p), W ell p t=φ ell p ∧
      v0≤t/(1-p) ∧ t/(1-p)≤v0+p := by
  have P' : p∈Ico (0:ℝ) 1 := ⟨P.1.le,P.2⟩
  have P0 := sub_pos.mpr P.2
  have EU := edge_positive_and_interior P
  have FS := F_strict_in_v P'
  have FL := F_decreases_from_zero P' V0
  rw [Vell] at FL
  by_cases H : ell≤edgeD (√p)
  · let v := edge p/(1-p)
    have VV : v∈Ioo (0:ℝ) 1 := vv_legal P' EU
    have D := F_eq_count_slope (ell:=ell) P' VV
    change deriv (W ell p) ((1-p)*(edge p/(1-p)))=F p v-ell at D
    rw [show (1-p)*(edge p/(1-p))=edge p by field_simp [P0.ne'],true_edge_slope P] at D
    have Lower : v0≤v := by
      by_contra! R
      have G := FS VV V0 R
      linarith only [H,D,FL,G]
    have RT : √p∈Icc (0:ℝ) 1 :=
      ⟨sqrt_nonneg _,by simpa using sqrt_le_sqrt P.2.le⟩
    have RV : v=2*√p/(1+√p) := by
      unfold v edge
      have Z : (√p)^2=p := sq_sqrt P.1.le
      field_simp [P0.ne',show 1+√p≠0 by linarith [RT.1]]
      nlinarith only [Z]
    have Hi := edge_v_upper RT
    rw [sq_sqrt P.1.le,←RV] at Hi
    exact ⟨edge p,⟨le_rfl,EU.2.le⟩,(after_join_is_edge P H).symm,Lower,by linarith only [Hi,V61]⟩
  · have S : edgeD (√p)≤ell := (lt_of_not_ge H).le
    have P49 : p≤0.49 := by
      by_contra! HP
      have U : √p∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr P.1,by simpa using sqrt_lt_sqrt P.1.le P.2⟩
      have Q : (0.70:ℝ)≤√p := by
        have HH := sqrt_le_sqrt HP.le
        rw [show (0.49:ℝ)=0.70^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ)≤0.70)] at HH
        exact HH
      linarith only [edgeD_high,edgeD_mono (by norm_num : (0.70:ℝ)∈Ioo 0 1) U Q,S,L]
    obtain ⟨t,T,TE,Eq,Min⟩ := actual_count_envelope_attained (ell:=ell) P
    let v := t/(1-p)
    have VV : v∈Ioo (0:ℝ) 1 := vv_legal P' T
    have LE : ∀ u∈Icc (0:ℝ) (1-p), W ell p t≤W ell p u := by
      intro u U
      rw [Eq,before_join_is_unconstrained ⟨P.1.le,P.2.le⟩ P.2 (Or.inr S)]
      unfold unφ
      have BD : BddBelow ((fun v=>W ell p ((1-p)*v)) '' Icc (0:ℝ) 1) :=
        (isCompact_Icc.image ((FranklV22YZB18CountMinimizer.continuous_W ell p).comp
          (continuous_const.mul continuous_id))).bddBelow
      refine csInf_le BD ⟨u/(1-p),⟨div_nonneg U.1 P0.le,(div_le_one P0).mpr U.2⟩,?_⟩
      congr 1
      field_simp [P0.ne']
    have D0 : deriv (W ell p) t=0 := by
      apply IsLocalMin.deriv_eq_zero
      filter_upwards [Ioo_mem_nhds T.1 T.2] with u U
      exact LE u ⟨U.1.le,U.2.le⟩
    have E := F_eq_count_slope (ell:=ell) P' VV
    change deriv (W ell p) ((1-p)*(t/(1-p)))=F p v-ell at E
    rw [show (1-p)*(t/(1-p))=t by field_simp [P0.ne'],D0] at E
    have Lo : v0≤v := by
      by_contra! R
      linarith only [FS VV V0 R,E,FL]
    have Hi : v≤v0+p := by
      by_cases J : v0+p<1
      · by_contra! R
        have U : v0+p∈Ioo (0:ℝ) 1 := ⟨by linarith [V0.1,P.1],J⟩
        linarith only [FS U VV R,E,Vell,barrier_increases ⟨P.1.le,P49⟩ V61 J]
      · exact VV.2.le.trans (le_of_not_gt J)
    exact ⟨t,⟨TE,T.2.le⟩,Eq,Lo,Hi⟩

end FranklV22YZB39Barrier
#print axioms FranklV22YZB39Barrier.F_eq_count_slope
#print axioms FranklV22YZB39Barrier.partialP_lower
#print axioms FranklV22YZB39Barrier.edge_v_upper

#print axioms FranklV22YZB39Barrier.actual_optimizer_in_barrier
