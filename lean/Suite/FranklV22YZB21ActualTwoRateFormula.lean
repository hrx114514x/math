import Suite.FranklV22YZB21ActualCountFitContact
import Suite.FranklV22YZB20ZeroLive
import Suite.FranklV22YZB18EntropyTowers

namespace FranklV22YZB21ActualTwoRateFormula
open Real Set Finset
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyRawTransfer (sourceS sourceA rank referenceDiff)
open FranklV22YZLateS30RawAccount (originalB originalL originalK originalF)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZB18CalibratedCountEndpoints (calibration ellAt actual_calibrated_zero_count)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18LiteralIdentity (actualScalar C β M W K0 commonBaseline)
open FranklV22YZB20ActualCommon (tplus commonKernel actual_common_root_parameters)
open FranklV22YZB20ZeroLive (original_common_kernel_zero)
open FranklV22YZB20ExactContact (actual_B20_contact_at_fit)
open FranklV22YZB21ActualCountFitContact (original_calibrated_count_fit_edge_contact)
open FranklV22YZLateB18CountInterface (avg)

noncomputable def mass (m q : ℝ) (b : Bool) := if b then m/q else 1-m/q
def rate (q : ℝ) (b : Bool) := if b then q else 0
noncomputable def live2 (m q : ℝ) := (m/q)^2
noncomputable def countOneEdge (q : ℝ) := 2*q*(1-q)
noncomputable def α₂ (m q : ℝ) :=
  (1-m*m)*bitEntropy (2*m/(1+m))-live2 m q*(1-q^2)*bitEntropy (2*q/(1+q))-
    (1-live2 m q)*bitEntropy (calibration m q)

noncomputable def S2 (m q : ℝ) :=
  actualScalar (fun s : Bool×Bool=>mass m q s.1*mass m q s.2)
    (fun s : Bool×Bool=>rate q s.1*rate q s.2)
    (φ (ellAt m q)) m (ellAt m q) (m*A0 q) (tplus m q)
    (∑ b,mass m q b*commonKernel m q (rate q b))

noncomputable def pooledTwoRate (a m q : ℝ) :=
  live2 m q*bitEntropy (q^2+a*countOneEdge q)+(1-live2 m q)*bitEntropy (a*calibration m q)-
    bitEntropy m-bitEntropy (sourceS*sourceS+2*a*sourceS*(1-sourceS))+bitEntropy sourceS

/-- Original B.42, exact zero/live scalar. No numerical lower on this scalar
or arbitrary diagonal and cross laws is part of this identity. -/
theorem original_B42_exact_two_rate {m q : ℝ}
    (HM : m∈Icc (0.6112:ℝ) 0.640) (HQ : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    let b := live2 m q
    let e := m*A0 q
    let u := b*bitEntropy (q^2)
    S2 m q =
      (originalB+originalL)*(u-e-referenceDiff)+(1-2*sourceA)*(bitEntropy m-e)+
      sourceA*(bitEntropy (m*m)-u+α₂ m q)+
      0.03*pooledTwoRate (1/4) m q+0.97*pooledTwoRate (1/8) m q+
      originalL*(rank m-rank sourceS)+0.00145 := by
  dsimp only
  have M0 : m∈Ioo (0:ℝ) 1 := ⟨by linarith [HM.1],by linarith [HM.2]⟩
  have Q0 : q∈Ioo (0:ℝ) 1 := ⟨by linarith [HQ.1],by linarith [HQ.2]⟩
  have Cq := original_calibrated_count_fit_edge_contact HM HQ
  have C0 := (actual_calibrated_zero_count m q 0 M0 Q0 (by norm_num)).1.symm
  have Eprod :
      avg (fun s : Bool×Bool=>mass m q s.1*mass m q s.2)
        (fun s=> M*bitEntropy (rate q s.1*rate q s.2)+φ (ellAt m q) (rate q s.1*rate q s.2)) =
      live2 m q*(M*bitEntropy (q^2)+W (ellAt m q) (q^2) (countOneEdge q))+
          (1-live2 m q)*W (ellAt m q) 0 (calibration m q) := by
    have h : bitEntropy 0=0 := by simp [bitEntropy,FranklV10Coupling.entropyTerm]
    unfold avg live2
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,mass,rate,if_true,if_false,Bool.false_eq_true,
      mul_zero,zero_mul,zero_add,add_zero,h,C0,←pow_two,Cq,countOneEdge]
    ring
  have EC0 := original_common_kernel_zero HM HQ MQ
  have ECq := (div_eq_iff (mul_pos M0.1 Q0.1).ne').mp (actual_B20_contact_at_fit HM HQ MQ)
  have EA : 0≤A0 (q^2)-originalK := by
    have U := (actual_common_root_parameters HM HQ MQ).1
    change 0<m*√(A0 (q^2)-originalK) at U
    exact (sqrt_pos.mp (pos_of_mul_pos_right U M0.1.le)).le
  have T2 : (tplus m q)^2=m^2*(A0 (q^2)-originalK) := by
    unfold tplus
    rw [mul_pow,sq_sqrt EA]
  have Ecom : commonBaseline m (tplus m q) (∑ b,mass m q b*commonKernel m q (rate q b)) =
        m^2*A0 (q^2) := by
    simp only [commonBaseline,T2,Fintype.sum_bool,mass,rate,Bool.false_eq_true,if_false,if_true,
      EC0,mul_zero,zero_add,add_zero,ECq]
    field_simp [Q0.1.ne'] <;> ring
  have Tcount : live2 m q*countOneEdge q+(1-live2 m q)*calibration m q=2*m*(1-m) := by
    unfold live2 countOneEdge calibration
    field_simp [Q0.1.ne', (add_pos M0.1 Q0.1).ne']
    ring
  have EdgeRatio : countOneEdge q/(1-q^2)=2*q/(1+q) := by
    unfold countOneEdge
    have Q2 : q^2<1 := pow_lt_one₀ Q0.1.le Q0.2 two_ne_zero
    field_simp [(sub_pos.mpr Q2).ne',show 1+q≠0 by linarith [Q0.1]]
    ring
  have Mcomp : 1-(1-m)/(1+m)=2*m/(1+m) := by
    field_simp [show 1+m≠0 by linarith [M0.1]]
    ring
  have AU := FranklV22YZB18EntropyTowers.original_unconditional_count_entropy m M0
  have AU' : (1-m*m)*bitEntropy (2*m/(1+m)) =
      2*bitEntropy m-2*m*(1-m)*log 2-bitEntropy (m*m) := by
    rw [←Mcomp,FranklV22YZB18EntropyTowers.bitEntropy_complement,AU]
  have hA : m^2*A0 (q^2) = bitEntropy (q^2)*live2 m q := by
    unfold A0 live2
    field_simp [Q0.1.ne'] <;> ring
  unfold S2 actualScalar
  rw [Eprod,Ecom,hA]
  unfold C β M W K0 α₂ pooledTwoRate originalF FranklV22YZLateOuterNumerator.physicalF
  simp only [zero_add,sub_zero,div_one,one_mul]
  rw [EdgeRatio]
  linear_combination (-(ellAt m q))*Tcount + (-sourceA)*AU'

end FranklV22YZB21ActualTwoRateFormula
#print axioms FranklV22YZB21ActualTwoRateFormula.original_B42_exact_two_rate
