import Suite.FranklV22YZLateOuterNumerator
import Suite.FranklV22YZLatePhysicalBinomialReserve

namespace FranklV22YZLateOuterNumerator
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet FranklV22YZEarlyActualJetProgram
open FranklV22YZLatePhysicalBinomialReserve (xi xiMixed)
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer

noncomputable def physicalF (a m : ℝ) := bitEntropy (m*m+2*a*m*(1-m))-bitEntropy m
noncomputable def physicalOffset (allowance : ℝ) (m : ℝ) :=
  (1+sourceΓ)*referenceDiff-allowance/sourceT+
    ((2*sourceA-1)*bitEntropy m+sourceν*referenceDiff-
      (sourceA-xiMixed m)*bitEntropy (m*m)+
      0.03*(physicalF (1/4) sourceS-physicalF (1/4) m)+
      0.97*(physicalF (1/8) sourceS-physicalF (1/8) m))/sourceT-
    sourceΓ*(rank m-rank sourceS)

theorem actual_xi_calculation {a m : ℝ} (A : 0≤a) (m0 : 0<m) (m1 : m<1) :
    xi a m=(1+(0-log (2*a+(1-2*a)*m))/(0-log m))/2 := by
  have K : m*m+2*a*m*(1-m)=m*(2*a+(1-2*a)*m) := by ring
  have Q : 0<2*a+(1-2*a)*m := by
    rw [show 2*a+(1-2*a)*m=m+2*a*(1-m) by ring]
    exact add_pos_of_pos_of_nonneg m0 (mul_nonneg (mul_nonneg (by norm_num) A) (sub_nonneg.mpr m1.le))
  have U : log m≠0 := (log_neg m0 m1).ne
  unfold xi
  rw [K,log_mul m0.ne' Q.ne',log_mul m0.ne' m0.ne']
  have L := log_neg m0 m1
  have V : log m+log m≠0 := (add_neg L L).ne
  field_simp [U,V] <;> ring_nf <;> simp

theorem beta_exact :
    beta=1+sourceΓ-(2*sourceA-1-sourceν)/sourceT := by
  norm_num [beta,β,realE,c,ab,sb,mb,db,lb,hb,opR,mix,G,S,T,ν,A,
    sourceA,sourceΓ,sourceS,sourceT,sourceν,bitEntropy_eq_bin,FranklV22ShiftLateScalar.h_eq_bin,
    Rat.cast_ofScientific]

theorem physical_offset_exact {m : ℝ} (m0 : 0<m) (m1 : m<1) (allowance : ℚ) :
    offset allowance m=physicalOffset (allowance:ℝ) m := by
  unfold physicalOffset
  rw [show xiMixed m=0.03*((1+(0-log (2*(1/4:ℝ)+(1-2*(1/4:ℝ))*m))/(0-log m))/2)+
    0.97*((1+(0-log (2*(1/8:ℝ)+(1-2*(1/8:ℝ))*m))/(0-log m))/2) from by
      unfold xiMixed
      rw [actual_xi_calculation (by norm_num : 0≤(1/4:ℝ)) m0 m1,
          actual_xi_calculation (by norm_num : 0≤(1/8:ℝ)) m0 m1]]
  norm_num [offset,offsetE,realE,c,ab,sb,mb,db,lb,hb,opR,physicalOffset,physicalF,mix,G,S,T,ν,A,d0,
    xiE,κ,fE,pool,rankE,Θ,sourceA,sourceΓ,sourceS,sourceT,sourceν,sourceθ,referenceDiff,rank,
    bitEntropy_eq_bin,FranklV22ShiftLateScalar.h_eq_bin,Rat.cast_ofScientific,pow_two]
  <;> ring

end FranklV22YZLateOuterNumerator
#print axioms FranklV22YZLateOuterNumerator.beta_exact
#print axioms FranklV22YZLateOuterNumerator.physical_offset_exact
