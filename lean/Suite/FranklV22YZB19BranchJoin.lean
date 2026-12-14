import Suite.FranklV22YZB19UnconstrainedConcavity
import Suite.FranklV22YZB18SlopePriceEdge
import Suite.FranklV22YZB18CalibratedCountEndpoints
import Suite.FranklV22YZB19ActualCalibrationWindow

namespace FranklV22YZB19BranchJoin
open Real Set
open FranklV22YZB18LiteralIdentity (W)
open FranklV22YZB18CountConvexity (original_W_quadratic_support)
open FranklV22YZLateB18CountInterface (edge)
open FranklV22YZB18SlopePrice
open FranklV22YZB18ActualCountEnvelope (φ actual_count_envelope_attained)
open FranklV22YZB19UnconstrainedConcavity (unφ)
open FranklV22ShiftRatLog (lower upper directed_log)

theorem edge_positive_and_interior {p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    edge p∈Ioo (0:ℝ) (1-p) := by
  have U : √p∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.2 P.1,by simpa only [sqrt_one] using sqrt_lt_sqrt P.1.le P.2⟩
  have X := sq_sqrt P.1.le
  have H := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) U.1) (sub_pos.mpr U.2)
  have Q := sq_pos_of_pos (sub_pos.mpr U.2)
  unfold edge
  constructor <;> nlinarith only [H,Q,X]

theorem true_edge_slope {p ell : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    deriv (W ell p) (edge p) = edgeD (√p)-ell := by
  have U : √p∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.2 P.1,by simpa only [sqrt_one] using sqrt_lt_sqrt P.1.le P.2⟩
  have E := sq_sqrt P.1.le
  have H := (actual_K0_edge_derivative U).sub ((hasDerivAt_id (2*√p*(1-√p))).const_mul ell)
  have F : 2*√p*(1-√p)=edge p := by unfold edge; nlinarith only [E]
  rw [E,F] at H
  exact H.deriv.trans (by ring)

theorem before_join_is_unconstrained {p ell : ℝ} (P : p∈Icc (0:ℝ) 1) (P1 : p<1)
    (D : p=0 ∨ edgeD (√p)≤ell) : φ ell p=unφ ell p := by
  rcases P.1.eq_or_lt with Z|Z
  · simp [←Z,edge,φ,unφ]
  have PI : p∈Ioo (0:ℝ) 1 := ⟨Z,P1⟩
  have E := edge_positive_and_interior PI
  obtain ⟨τ,T,F,H,M⟩ := actual_count_envelope_attained (ell:=ell) PI
  have B : BddBelow ((fun v=>W ell p ((1-p)*v)) '' Icc (0:ℝ) 1) :=
    (isCompact_Icc.image ((FranklV22YZB18CountMinimizer.continuous_W ell p).comp
      (continuous_const.mul continuous_id))).bddBelow
  have D' : deriv (W ell p) (edge p)≤0 := by
    rw [true_edge_slope PI]
    exact sub_nonpos.mpr (D.resolve_left Z.ne')
  apply le_antisymm
  · unfold unφ
    refine le_csInf ⟨W ell p ((1-p)*0),⟨0,by norm_num,rfl⟩⟩ ?_
    rintro z ⟨v,V,rfl⟩
    let t := (1-p)*v
    have TP : t∈Icc (0:ℝ) (1-p) := ⟨mul_nonneg (sub_nonneg.mpr P1.le) V.1,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left V.2 (sub_nonneg.mpr P1.le)⟩
    change φ ell p≤W ell p t
    by_cases TT : edge p≤t
    · rw [←H]
      exact M t ⟨TT,TP.2⟩
    · have Q := original_W_quadratic_support (ell:=ell) ⟨P.1,P1⟩ E TP
      have C : 0≤2*Da*((t-edge p)^2/(1-p)) := by
        have D0 : 0≤Da := sub_nonneg.mpr FranklV22YZLateS30RawAccount.sourceA_above_weighted_trigger
        exact mul_nonneg (mul_nonneg (by norm_num) D0) (div_nonneg (sq_nonneg _) (sub_nonneg.mpr P1.le))
      have L := mul_nonneg_of_nonpos_of_nonpos D' (sub_nonpos.mpr (le_of_not_ge TT))
      have HM := M (edge p) ⟨le_rfl,E.2.le⟩
      rw [H] at HM
      exact HM.trans (by linarith only [Q,C,L])
  · rw [←H]
    unfold unφ
    apply csInf_le B
    refine ⟨τ/(1-p),⟨div_nonneg T.1.le (sub_nonneg.mpr P1.le),(div_le_one (sub_pos.mpr P1)).mpr T.2.le⟩,?_⟩
    congr 1
    field_simp [(sub_pos.mpr P1).ne']

theorem after_join_is_edge {p ell : ℝ} (P : p∈Ioo (0:ℝ) 1) (D : ell≤edgeD (√p)) :
    φ ell p=W ell p (edge p) := by
  have E := edge_positive_and_interior P
  obtain ⟨τ,T,F,H,M⟩ := actual_count_envelope_attained (ell:=ell) P
  have A := original_W_quadratic_support (ell:=ell) ⟨P.1.le,P.2⟩ E ⟨T.1.le,T.2.le⟩
  have D' : 0≤deriv (W ell p) (edge p) := by rw [true_edge_slope P]; exact sub_nonneg.mpr D
  have C : 0≤2*Da*((τ-edge p)^2/(1-p)) := by
    have D0 : 0≤Da := sub_nonneg.mpr FranklV22YZLateS30RawAccount.sourceA_above_weighted_trigger
    exact mul_nonneg (mul_nonneg (by norm_num) D0) (div_nonneg (sq_nonneg _) (sub_nonneg.mpr P.2.le))
  have L := mul_nonneg D' (sub_nonneg.mpr F)
  rw [←H]
  exact le_antisymm (M (edge p) ⟨le_rfl,E.2.le⟩) (by linarith only [A,C,L])

theorem edgeD_high : (0.80:ℝ)<edgeD 0.70 := by
  have H := FranklV22YZB19ActualCalibrationWindow.sourceA_lower
  have K1 := directed_log (7/3:ℚ) (by norm_num) (by native_decide)
  have K2 := directed_log (27/17:ℚ) (by norm_num) (by native_decide)
  have K3 := directed_log (61/31:ℚ) (by norm_num) (by native_decide)
  have K4 := directed_log (2:ℚ) (by norm_num) (by native_decide)
  have B : (0.847:ℚ)<lower (7/3) ∧ 0.462<lower (27/17) ∧
      0.676<lower (61/31) ∧ 0.693<lower 2 := by native_decide
  have L1 : (0.847:ℝ)<log (7/3:ℝ) := by
    have P := (Rat.cast_lt (K:=ℝ)).mpr B.1
    push_cast at P K1
    exact P.trans_le K1.1
  have L2 : (0.462:ℝ)<log (27/17:ℝ) := by
    have P := (Rat.cast_lt (K:=ℝ)).mpr B.2.1
    push_cast at P K2
    exact P.trans_le K2.1
  have L3 : (0.676:ℝ)<log (61/31:ℝ) := by
    have P := (Rat.cast_lt (K:=ℝ)).mpr B.2.2.1
    push_cast at P K3
    exact P.trans_le K3.1
  have L4 : (0.693:ℝ)<log 2 := by
    have P := (Rat.cast_lt (K:=ℝ)).mpr B.2.2.2
    push_cast at P K4
    exact P.trans_le K4.1
  have D0 : 0≤Da := sub_nonneg.mpr FranklV22YZLateS30RawAccount.sourceA_above_weighted_trigger
  have P := mul_le_mul_of_nonneg_left L1.le D0
  have Q := mul_le_mul_of_nonneg_left L4.le FranklV22YZEarlyRawTransfer.sourceA_nonneg
  unfold edgeD
  rw [show (0.70:ℝ)/(1-0.70)=7/3 by norm_num,
    show ((1+(1-2*(1/4:ℝ))*0.70)/(2*(1/4)+(1-2*(1/4))*0.70))=27/17 by norm_num,
    show ((1+(1-2*(1/8:ℝ))*0.70)/(2*(1/8)+(1-2*(1/8))*0.70))=61/31 by norm_num]
  unfold Da at P ⊢
  linarith only [H,P,Q,L2,L3]

theorem edgeD_continuousOn : ContinuousOn edgeD (Icc (0.55:ℝ) 0.70) := by
  intro u U
  have A : 0<u := by linarith [U.1]
  have B : 0<1-u := by linarith [U.2]
  have aux (a : ℝ) (P : a∈Icc (1/8:ℝ) (1/4)) :
      ContinuousAt (fun z:ℝ=>log ((1+(1-2*a)*z)/(2*a+(1-2*a)*z))) u := by
    have L := mul_nonneg (show 0≤1-2*a by linarith [P.2]) A.le
    have Q : 0<2*a+(1-2*a)*u := by linarith [P.1]
    have R : 0<1+(1-2*a)*u := by linarith
    have D : ContinuousAt (fun z:ℝ=>(1+(1-2*a)*z)/(2*a+(1-2*a)*z)) u :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.div
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt Q.ne'
    exact D.log (div_pos R Q).ne'
  have Z : ContinuousAt (fun z:ℝ=>log (z/(1-z))) u :=
    (continuous_id.continuousAt.div
      (continuous_const.sub continuous_id).continuousAt B.ne').log (div_pos A B).ne'
  unfold edgeD
  exact ((((continuousAt_const.mul Z).add continuousAt_const).add
    (continuousAt_const.mul (aux (1/4) (by norm_num)))).add
    (continuousAt_const.mul (aux (1/8) (by norm_num)))).continuousWithinAt

theorem actual_join_exists {ell : ℝ} (L : ell∈Icc (0.58:ℝ) 0.80) :
    ∃ u∈Ioo (0.55:ℝ) 0.70, edgeD u=ell := by
  have P : ell∈Icc (edgeD 0.55) (edgeD 0.70) :=
    ⟨edgeD_cutoff.le.trans L.1,L.2.trans edgeD_high.le⟩
  obtain ⟨u,U,E⟩ := intermediate_value_Icc (by norm_num : (0.55:ℝ)≤0.70) edgeD_continuousOn P
  have S1 : (0.55:ℝ)≠u := by
    intro K
    rw [←K] at E
    linarith only [E,edgeD_cutoff,L.1]
  have S2 : u≠(0.70:ℝ) := by
    intro K
    rw [K] at E
    linarith only [E,edgeD_high,L.2]
  exact ⟨u,⟨lt_of_le_of_ne U.1 S1,lt_of_le_of_ne U.2 S2⟩,E⟩

end FranklV22YZB19BranchJoin
#print axioms FranklV22YZB19BranchJoin.before_join_is_unconstrained
#print axioms FranklV22YZB19BranchJoin.after_join_is_edge
#print axioms FranklV22YZB19BranchJoin.actual_join_exists

