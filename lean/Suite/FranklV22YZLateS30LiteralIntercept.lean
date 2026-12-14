import Suite.FranklV22YZHighConstant
import Suite.FranklV22YZLateS30RawAccount

namespace FranklV22YZLateS30LiteralIntercept
open FranklV22ShiftJoinNumbers FranklV22ShiftAnalyticTableR
open FranklV22ShiftRatEntropy (Hlo Hhi bounded_h)
open FranklV22ShiftEntropyConcave (h)
open FranklV22YZHighConstant (C₀ b L μ y₂ y₃ s low numeric_inputs)
open FranklV22YZEarlyRawTransfer
open FranklV22YZLateS30RawAccount (originalF originalR)
open FranklV22YZLateOuterNumerator (physicalF)
open FranklV10MaskedConstants (bitEntropy)

def upper : ℚ :=
  0.03*Hhi y₂+0.97*Hhi y₃+b*Hhi (s^2)+L*Hhi μ-
    (1+b+L)*Hlo s-qTheta*0.000072-(1-qTheta)*0.00145

theorem exact_tighter_q :
    (0.000036441047:ℚ)<low ∧ upper<(0.000036441048:ℚ) := by native_decide

noncomputable def literalC₀ : ℝ :=
  originalF sourceS+sourceν*referenceDiff+
    sourceT*(referenceDiff+sourceΓ*(bitEntropy (sourceθ*sourceS+originalR*(sourceS*sourceS))-
      bitEntropy sourceS))

theorem literal_C₀_eq : literalC₀=C₀ := by
  unfold literalC₀ C₀ originalF physicalF referenceDiff originalR
  simp only [bitEntropy_eq_bin,FranklV22ShiftLateScalar.h_eq_bin]
  norm_num [sourceS,sourceΓ,sourceT,sourceν,sourceθ,b,L,μ,y₂,y₃,s,qTheta] <;> ring

theorem original_B5_K4_intercept_enclosure :
    (0.000036441047:ℝ)<literalC₀-sourceθ*0.000072-originalR*0.00145 ∧
      literalC₀-sourceθ*0.000072-originalR*0.00145<(0.000036441048:ℝ) := by
  have Eθ : sourceθ=theta := by norm_num [sourceθ,sourceS,theta]
  rw [literal_C₀_eq,Eθ,show originalR=1-theta by unfold originalR; rw [Eθ]]
  obtain ⟨hy₂,hy₃,hs2,hμ,hs,_⟩ := numeric_inputs
  have A := bounded_h y₂ hy₂
  have B := bounded_h y₃ hy₃
  have D := bounded_h (s^2) hs2
  have M := bounded_h μ hμ
  have S := bounded_h s hs
  have b0 : 0≤(b:ℝ) := by norm_num [b]
  have l0 : 0≤(L:ℝ) := by norm_num [L]
  have f0 : 0≤1+(b:ℝ)+(L:ℝ) := by linarith only [b0,l0]
  constructor
  · have N : (0.000036441047:ℝ)<(low:ℝ) := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr exact_tighter_q.1
    apply N.trans_le
    unfold low C₀
    push_cast
    rw [theta_cast]
    apply sub_le_sub_right
    apply sub_le_sub_right
    exact sub_le_sub (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left A.1 (by norm_num))
      (mul_le_mul_of_nonneg_left B.1 (by norm_num)))
      (mul_le_mul_of_nonneg_left (by simpa only [Rat.cast_pow] using D.1) b0))
      (mul_le_mul_of_nonneg_left M.1 l0)) (mul_le_mul_of_nonneg_left S.2 f0)
  · have N : (upper:ℝ)<(0.000036441048:ℝ) := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr exact_tighter_q.2
    refine lt_of_le_of_lt ?_ N
    unfold upper C₀
    push_cast
    rw [theta_cast]
    apply sub_le_sub_right
    apply sub_le_sub_right
    exact sub_le_sub (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left A.2 (by norm_num))
      (mul_le_mul_of_nonneg_left B.2 (by norm_num)))
      (mul_le_mul_of_nonneg_left (by simpa only [Rat.cast_pow] using D.2) b0))
      (mul_le_mul_of_nonneg_left M.2 l0)) (mul_le_mul_of_nonneg_left S.1 f0)

end FranklV22YZLateS30LiteralIntercept
#print axioms FranklV22YZLateS30LiteralIntercept.literal_C₀_eq
#print axioms FranklV22YZLateS30LiteralIntercept.original_B5_K4_intercept_enclosure
