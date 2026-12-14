import Suite.FranklV22YZB21K3Mean
import Suite.FranklV22YZB19CalibrationMean
set_option maxHeartbeats 2500000
namespace FranklV22YZB21K3Compact
open Real Set
open FranklV22YZB21ActualTwoRateFormula (S2 original_B42_exact_two_rate α₂ live2 pooledTwoRate countOneEdge)
open FranklV22YZB18LiteralIdentity (β W K0)
open FranklV22YZB18CalibratedCountEndpoints (calibration ellAt calibration_legal)
open FranklV22YZB18CountConvexity (W_first)
open FranklV22YZB19CalibrationMean (calibration_derivative)
open FranklV22YZEarlyRawTransfer (sourceA sourceS sourceθ rank referenceDiff)
open FranklV22YZLateS30RawAccount (originalB originalL)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)
open FranklV10MaskedCurvature (entropySlope bitEntropy_deriv)

noncomputable def constPool (a : ℝ) :=
  bitEntropy (sourceS*sourceS+2*a*sourceS*(1-sourceS))-bitEntropy sourceS

noncomputable def constNum : ℝ :=
  0.00145-(originalB+originalL)*referenceDiff-0.03*constPool (1/4)-0.97*constPool (1/8)

noncomputable def fixedFit (q : ℝ) :=
  (originalB+originalL-sourceA)*A0 (q^2)-
    sourceA*(1/q^2-1)*bitEntropy (2*q/(1+q))+
    (0.03*bitEntropy (q^2+(1/4)*countOneEdge q)+
      0.97*bitEntropy (q^2+(1/8)*countOneEdge q))/q^2

noncomputable def compactNorm (m q : ℝ) :=
  fixedFit q-(β*A0 q+2*sourceA*log 2)/m+2*sourceA*log 2+constNum/m^2+
    (1/m^2-1/q^2)*K0 0 (calibration m q)+originalL*(rank m-rank sourceS)/m^2

theorem compact_original_normalized {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    compactNorm m q=S2 m q/m^2 := by
  have M0 : m∈Ioo (0:ℝ) 1 := ⟨by linarith [M.1],by linarith [M.2]⟩
  have M1 : 1+m≠0 := by linarith [M0.1]
  have Q0 : q≠0 := by linarith [Q.1]
  have E : 1-(1-m)/(1+m)=2*m/(1+m) := by field_simp [M1]; ring
  have AU := FranklV22YZB18EntropyTowers.original_unconditional_count_entropy m M0
  have AU' : (1-m*m)*bitEntropy (2*m/(1+m)) =
      2*bitEntropy m-2*m*(1-m)*log 2-bitEntropy (m*m) := by
    rw [←E,FranklV22YZB18EntropyTowers.bitEntropy_complement]
    exact AU
  have M2 : m^2≠0 := pow_ne_zero _ M0.1.ne'
  have L2 : m^2/q^2=live2 m q := by unfold live2; rw [div_pow]
  have T1 (r : ℝ) : r/m*m^2=m*r := by
    field_simp [M0.1.ne']
    <;> ring
  have T2 (r : ℝ) : r/m^2*m^2=r := div_mul_cancel₀ _ M2
  have T3 (r : ℝ) : ((1/m^2-1/q^2)*r)*m^2=(1-live2 m q)*r := by
    rw [←L2]
    linear_combination (r*T2 1)
  have HC : compactNorm m q*m^2 =
      m^2*fixedFit q-m*(β*A0 q+2*sourceA*log 2)+m^2*(2*sourceA*log 2)+constNum+
      (1-live2 m q)*K0 0 (calibration m q)+originalL*(rank m-rank sourceS) := by
    unfold compactNorm
    linear_combination -T1 (β*A0 q+2*sourceA*log 2)+T2 constNum+T3 (K0 0 (calibration m q))+
      T2 (originalL*(rank m-rank sourceS))
  have HF : m^2*fixedFit q =
      (originalB+originalL-sourceA)*(live2 m q*bitEntropy (q^2))-
      sourceA*(live2 m q-m^2)*bitEntropy (2*q/(1+q))+
      live2 m q*(0.03*bitEntropy (q^2+(1/4)*countOneEdge q)+
        0.97*bitEntropy (q^2+(1/8)*countOneEdge q)) := by
    unfold fixedFit A0
    rw [←L2]
    ring
  apply (eq_div_iff M2).mpr
  rw [HC,HF,original_B42_exact_two_rate M Q MQ]
  unfold constNum constPool β pooledTwoRate α₂ K0
  rw [AU']
  simp only [zero_add,sub_zero,div_one,one_mul]
  have BM : live2 m q*(1-q^2)=live2 m q-m^2 := by
    rw [mul_sub,mul_one,←L2,div_mul_cancel₀ _ (pow_ne_zero _ Q0)]
  rw [BM]
  ring

noncomputable def rankSlope (m : ℝ) :=
  entropySlope (sourceθ*m+(1-sourceθ)*(m*m))*(sourceθ+2*(1-sourceθ)*m)-
    sourceθ*entropySlope m-2*(1-sourceθ)*m*entropySlope (m*m)

theorem rank_original_deriv {m : ℝ} (M : m∈Ioo (0:ℝ) 1) :
    HasDerivAt rank (rankSlope m) m := by
  have θ : sourceθ∈Ioo (0:ℝ) 1 := by norm_num [sourceθ,sourceS]
  have X : m*m∈Ioo (0:ℝ) 1 := ⟨mul_pos M.1 M.1,(mul_lt_of_lt_one_right M.1 M.2).trans M.2⟩
  have Y : sourceθ*m+(1-sourceθ)*(m*m)∈Ioo (0:ℝ) 1 := by
    constructor
    · exact add_pos (mul_pos θ.1 M.1) (mul_pos (sub_pos.mpr θ.2) X.1)
    · linarith only [mul_lt_mul_of_pos_left M.2 θ.1,mul_lt_mul_of_pos_left X.2 (sub_pos.mpr θ.2)]
  have P := (hasDerivAt_id m).mul (hasDerivAt_id m)
  have V := ((hasDerivAt_id m).const_mul sourceθ).add (P.const_mul (1-sourceθ))
  have D := (bitEntropy_deriv Y.1 Y.2).comp m V
  have H := (((D.sub ((bitEntropy_deriv M.1 M.2).const_mul sourceθ)).sub
    (((bitEntropy_deriv X.1 X.2).comp (h:=fun t : ℝ=>t*t) m P).const_mul (1-sourceθ))))
  convert H using 1
  simp only [rankSlope,id_eq,mul_one,one_mul]
  ring

noncomputable def compactSlope (m q : ℝ) :=
  (β*A0 q+2*sourceA*log 2)/m^2-2*(constNum+K0 0 (calibration m q))/m^3+
  (1/m^2-1/q^2)*ellAt m q*(2*q^2/(m+q)^2)+
    originalL*(rankSlope m/m^2-2*(rank m-rank sourceS)/m^3)

theorem compact_derivative {m q : ℝ} (M : m∈Ioo (0:ℝ) 1) (Q : q∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun u=>compactNorm u q) (compactSlope m q) m := by
  have T := calibration_legal M Q
  have H := W_first (ell:=0) (by norm_num : (0:ℝ)∈Ico 0 1)
    (t:=calibration m q) (by simpa using T)
  have WK : W 0 0=K0 0 := by funext t; simp [W]
  rw [WK] at H
  have E : HasDerivAt (K0 0) (ellAt m q) (calibration m q) := by
    unfold ellAt
    rwa [H.deriv]
  have K := E.comp m (calibration_derivative M.1 Q.1)
  have Inv := (hasDerivAt_const m (1:ℝ)).div (hasDerivAt_id m) M.1.ne'
  have Inv2 := (hasDerivAt_const m (1:ℝ)).div ((hasDerivAt_id m).pow 2)
    (pow_ne_zero _ M.1.ne')
  have I1 : HasDerivAt (fun t : ℝ=>1/t) (-1/m^2) m := by
    simpa only [id_eq,zero_mul,one_mul,zero_sub] using Inv
  have I2 : HasDerivAt (fun t : ℝ=>1/t^2) (-2/m^3) m := by
    convert Inv2 using 1
    norm_num
    field_simp [M.1.ne']
    <;> ring
  have R := rank_original_deriv M
  have HD := (((((I1.const_mul (-(β*A0 q+2*sourceA*log 2))).const_add (fixedFit q)).add_const
    (2*sourceA*log 2)).add (I2.const_mul constNum)).add
      ((I2.sub_const (1/q^2)).mul K)).add
      ((((R.sub_const (rank sourceS)).mul I2)).const_mul originalL)
  convert HD using 1
  · funext t
    simp only [compactNorm,Function.comp_def,id_eq]
    ring
  · simp only [compactSlope,Function.comp_def,id_eq,mul_one,zero_mul,zero_sub]
    ring

theorem actual_original_K3_compact_slope_closed {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    HasDerivWithinAt (fun u=>S2 u q/u^2) (compactSlope m q)
      (Icc (0.6112:ℝ) 0.640 ∩ Iic q) m := by
  have D := compact_derivative (m:=m) (q:=q)
    ⟨by linarith [M.1],by linarith [M.2]⟩ ⟨by linarith [Q.1],by linarith [Q.2]⟩
  refine D.hasDerivWithinAt.congr_of_mem (fun u U=>(compact_original_normalized U.1 Q U.2).symm) ⟨M,MQ⟩


noncomputable def paidNumerator (m q : ℝ) :=
  m*(β*A0 q+2*sourceA*log 2)-2*(constNum+K0 0 (calibration m q))+
  2*m*ellAt m q*(q-m)/(m+q)+
  originalL*(m*rankSlope m-2*(rank m-rank sourceS))-5.90174328*m^3

theorem paidNumerator_eq {m q : ℝ} (M : 0<m) (Q : 0<q) :
    paidNumerator m q=m^3*(compactSlope m q-5.90174328) := by
  have H2 (r : ℝ) : m^3*(r/m^2)=m*r := by
    field_simp [M.ne']
    <;> ring
  have H3 (r : ℝ) : m^3*(r/m^3)=r := by
    rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ M.ne')]
  have H (r : ℝ) :
      m^3*((1/m^2-1/q^2)*r*(2*q^2/(m+q)^2))=2*m*r*(q-m)/(m+q) := by
    field_simp [M.ne',Q.ne',(add_pos M Q).ne']
    <;> ring
  unfold paidNumerator compactSlope
  linear_combination -H2 (β*A0 q+2*sourceA*log 2)+H3 (2*(constNum+K0 0 (calibration m q)))-
    H (ellAt m q)-originalL*H2 (rankSlope m)+originalL*H3 (2*(rank m-rank sourceS))

theorem paidNumerator_positive_iff {m q : ℝ} (M : 0<m) (Q : 0<q) :
    0<paidNumerator m q ↔ (5.90174328:ℝ)<compactSlope m q := by
  rw [paidNumerator_eq M Q,mul_pos_iff_of_pos_left (pow_pos M _),sub_pos]


theorem original_K3_from_actual_paid_slice {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q)
    (Paid : ∀ u∈Ioo sourceS m, 0<paidNumerator u q) :
    S2 sourceS q/sourceS^2+5.90174328*(m-sourceS)≤S2 m q/m^2 := by
  have MS : sourceS≤m := by
    calc
      sourceS = (0.6112:ℝ) := by norm_num [sourceS]
      _ ≤ m := M.1
  rcases MS.eq_or_lt with E|MS
  · rw [←E]
    simp
  have SR : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
  have Q' : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  let f := fun u=>compactNorm u q
  have D (u : ℝ) (U : u∈Icc sourceS m) : HasDerivAt f (compactSlope u q) u :=
    compact_derivative ⟨by linarith [SR.1,U.1],by linarith [M.2,U.2]⟩ Q'
  obtain ⟨u,U,E⟩ := exists_deriv_eq_slope f MS
    (fun u U=>(D u U).continuousAt.continuousWithinAt)
    (fun u U=>(D u ⟨U.1.le,U.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(D u ⟨U.1.le,U.2.le⟩).deriv] at E
  have P := (paidNumerator_positive_iff (by linarith [SR.1,U.1]) Q'.1).mp (Paid u U)
  have EE := (eq_div_iff (sub_pos.mpr MS).ne').mp E
  change compactSlope u q*(m-sourceS)=compactNorm m q-compactNorm sourceS q at EE
  rw [compact_original_normalized M Q MQ,compact_original_normalized SR Q (MS.le.trans MQ)] at EE
  have L := mul_le_mul_of_nonneg_right P.le (sub_nonneg.mpr MS.le)
  linarith only [EE,L]

end FranklV22YZB21K3Compact
#print axioms FranklV22YZB21K3Compact.compact_original_normalized
#print axioms FranklV22YZB21K3Compact.actual_original_K3_compact_slope_closed

#print axioms FranklV22YZB21K3Compact.original_K3_from_actual_paid_slice
