import Suite.FranklV22YZLateFirstOuterAlternate
import Suite.FranklV22YZLateOuterTailRoot
import Suite.FranklV22YZLateOuterSmallTail

namespace FranklV22YZLateFirstOuterAlternateTail
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ bitEntropy_eq_bin)
open FranklV10MaskedConstants (bitEntropy)
open FranklV10MaskedCurvature (entropySlope)
open FranklV22YZLateFirstOuterConfig
open FranklV22YZLateFirstOuterAlternate
open FranklV22YZLateOuterTailRoot
open FranklV22YZLateOuterSmallTail
open FranklV22YZLateTwoRootRaw (Bk)
open FranklV22YZLateTwoRootPrice
open FranklV22YZLateOuterPairBoxes (atomicSite)

noncomputable def cutoff : ℝ := 1/512
private theorem cutoff0 : 0<cutoff := by norm_num [cutoff]
private theorem cutoff1 : cutoff<1 := by norm_num [cutoff]
private theorem cutoff_log : log cutoff= -9*log 2 := by
  rw [show cutoff=((2:ℝ)^9)⁻¹ by norm_num [cutoff],log_inv,log_pow]
  norm_num

private theorem cutoff_entropySlope_large : (0.6:ℝ)≤entropySlope (cutoff*cutoff) := by
  have P : 0<cutoff*cutoff := mul_pos cutoff0 cutoff0
  have J : 0<1-cutoff*cutoff := by norm_num [cutoff]
  have E : entropySlope (cutoff*cutoff)=log ((1-cutoff*cutoff)/(cutoff*cutoff)) := by
    rw [log_div J.ne' P.ne']; rfl
  rw [E]
  have A : (2:ℝ)≤(1-cutoff*cutoff)/(cutoff*cutoff) := by norm_num [cutoff]
  exact (by linarith [log_two_gt_d9] : (0.6:ℝ)≤log 2).trans (log_le_log (by norm_num) A)

private theorem cutoff_Bk_small (k : ℝ) (K : 0≤k) : Bk k (cutoff*cutoff)<0.001 := by
  have P : cutoff*cutoff∈Ioo (0:ℝ) 1 := by norm_num [cutoff]
  have H := entropy_cap P
  unfold cap at H
  rw [log_mul cutoff0.ne' cutoff0.ne',cutoff_log] at H
  have Z : log (2:ℝ)<0.694 := by linarith [log_two_lt_d9]
  have K' := mul_nonneg K (mul_nonneg cutoff0.le cutoff0.le)
  unfold Bk
  norm_num [cutoff] at H K' ⊢
  linarith only [H,K',Z]


theorem affine_minorant_analytic_zero_tail {x : ℝ}
    (CA : Holds αI trueIndependent) (CB : Holds βI trueEntropyPrice)
    (CK : Holds kI trueK) (CD : Holds δI trueDelta)
    (X : 0<x) (xd : x≤cutoff) :
    0.44*A0 x+0.33≤altSite x := by
  let m : ℝ := (compareM:ℝ)
  let τ : ℝ := (compareTau:ℝ)
  let k := trueK
  let δ := trueDelta
  let α := trueIndependent
  let β := trueEntropyPrice
  let η : ℝ := (altEta:ℝ)
  let γ := sourceΓ
  let Vx := twoBranch (x/m) (A0 (x*x)-k) τ 0.09 δ m
  have G : 0≤γ := by norm_num [γ,sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  have M : m=0.622 := by norm_num [m,compareM,Rat.cast_ofScientific]
  have T : τ=1.15135 := by norm_num [τ,compareTau,Rat.cast_ofScientific]
  have J : η=0.54 := by norm_num [η,altEta,Rat.cast_ofScientific]
  have α0 : 0≤α := (by norm_num [αI,Rat.cast_ofScientific] : (0:ℝ)≤(αI.lo:ℝ)).trans CA.1
  have β0 : 0≤β := (by norm_num [βI,Rat.cast_ofScientific] : (0:ℝ)≤(βI.lo:ℝ)).trans CB.1
  have βU : β≤1.9 := CB.2.trans (by norm_num [βI,Rat.cast_ofScientific])
  have k0 : 0≤k := (by norm_num [kI,Rat.cast_ofScientific] : (0:ℝ)≤(kI.lo:ℝ)).trans CK.1
  have kU : k≤0.6 := CK.2.trans (by norm_num [kI,Rat.cast_ofScientific])
  have δ0 : 0≤δ := (by norm_num [δI,Rat.cast_ofScientific] : (0:ℝ)≤(δI.lo:ℝ)).trans CD.1
  have δU : δ≤0.254 := CD.2.trans (by norm_num [δI,Rat.cast_ofScientific])
  have m0 : 0<m := by rw [M]; norm_num
  have τ0 : 0<τ := by rw [T]; norm_num
  have R : 0.001<m^2*τ^2-δ*0.09 := by rw [M,T]; linarith [δU]
  have Fee := original_D2_tail_constrained m0 τ0 δ0 (by norm_num : (0:ℝ)≤0.09)
    X xd cutoff1 (kU.trans cutoff_entropySlope_large) ((cutoff_Bk_small k k0).trans R)
  have rootBound : (1.26:ℝ)≤τ^2-δ*0.09/m^2 := by
    rw [M,T]
    norm_num
    linarith [δU]
  have V0 : 0≤Vx := (div_nonneg (mul_nonneg m0.le (by linarith only [rootBound])) X.le).trans Fee
  have X1 : x<1 := xd.trans_lt cutoff1
  have AX : 0≤A0 (x*x) := by
    unfold A0; rw [bitEntropy_eq_bin]
    exact div_nonneg (binEntropy_nonneg (mul_nonneg X.le X.le) (mul_le_one₀ X1.le X.le X1.le))
      (mul_nonneg X.le X.le)
  have hcap := (entropy_cap (show x∈Ioo (0:ℝ) 1 from ⟨X,X1⟩)).trans
    (entropy_cap_mono ⟨X,X1⟩ ⟨cutoff0,cutoff1⟩ xd)
  have capU : cap cutoff≤(0.0142:ℝ) := by
    unfold cap
    rw [cutoff_log]
    norm_num [cutoff]
    linarith only [log_two_lt_d9]
  have Bi : 0≤bitEntropy x := by rw [bitEntropy_eq_bin]; exact binEntropy_nonneg X.le X1.le
  have E : (β+0.44)*bitEntropy x+0.33*x≤η*m := by
    have A := (mul_le_mul_of_nonneg_right (show β+0.44≤2.34 by linarith only [βU]) Bi).trans
      (mul_le_mul_of_nonneg_left (hcap.trans capU) (by norm_num : (0:ℝ)≤2.34))
    have D := mul_le_mul_of_nonneg_left xd (by norm_num : (0:ℝ)≤0.33)
    rw [M,J]
    norm_num [cutoff] at D
    linarith only [A,D]
  have D : (β+0.44)*A0 x+0.33≤η*m/x := by
    apply (le_div_iff₀ X).2
    unfold A0
    convert E using 1
    field_simp [X.ne'] <;> ring
  change _≤α*A0 (x*x)+γ*Vx-β*A0 x+η*m/x
  linarith only [D,mul_nonneg α0 AX,mul_nonneg G V0]

end FranklV22YZLateFirstOuterAlternateTail
#print axioms FranklV22YZLateFirstOuterAlternateTail.affine_minorant_analytic_zero_tail
