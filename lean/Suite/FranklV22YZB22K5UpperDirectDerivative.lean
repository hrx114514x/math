import Suite.FranklV22YZB22K5UpperDerivative
import Suite.FranklV22YZB22K5ContactProgram

namespace FranklV22YZB22K5UpperDirectDerivative
open Real Set
open FranklV22YZB21K3Mean (E val add sub mul div h l c m q o z w2 w3 aE)
open FranklV22YZB22K5ContactProgram (pE W1E zp zz te ve ee uEdge)
open FranklV22YZB22K4ContactProgram (WE)
open FranklV22YZB22K4Endpoint (G1E lambdaE phi0E t0)
open FranklV22YZB22K5Coefficient (literal_G1 D1E)
open FranklV22YZB22K5OffContact (literal_WE literal_phi0)
open FranklV22YZB22K5EntropyContact (GH5 remD GH5D lambda5 D1)
open FranklV22YZB22K4Contact (edgeAnchorD)
open FranklV22YZB22Support (ell)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18CalibratedCountEndpoints (ellAt calibration)
open FranklV22YZB18CountConvexity (pt vv)
open FranklV22YZB19EdgeDerivative (edgeW edgeV_eq edgeSlope g1 zEdge zPrime)
open FranklV22YZB21K3CompactProgram (dhE actual_calibrated_slope_formula)
open FranklV22YZEarlyRawTransfer (sourceS sourceA)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV10MaskedCurvature (entropySlope)
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZEarlyDirectedFull (left right box_cases)
local infixl:65 " +. " => add
local infixl:65 " -. " => sub
local infixl:70 " *. " => mul
local infixl:70 " /. " => div
set_option maxHeartbeats 2200000

def lam := c 0.505 +. c 2.25 *. (q -. c 0.700)
def directE : E :=
  pE *. W1E -. (WE -. phi0E) -. E.sq pE *. G1E +.
    lam *. (c 0 -. l (o -. pE) -. pE -. E.sq pE *. D1E)

theorem literal_W1 {u q : ℝ} (U : u∈Ioo (0:ℝ) 1)
    (Q : q∈Icc (0.700:ℝ) 0.800) : val u q W1E = g1 (ell q) (u^2) := by
  have S : sourceS∈Ioo (0:ℝ) 1 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have P : u^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos U.1,pow_lt_one₀ U.1.le U.2 two_ne_zero⟩
  unfold g1 zPrime zEdge pt
  rw [edgeV_eq P,sqrt_sq U.1.le,uEdge U]
  unfold edgeSlope ell
  rw [sqrt_sq U.1.le,actual_calibrated_slope_formula S V]
  simp only [val,W1E,zz,zp,te,ve,ee,pE,lambdaE,t0,dhE,
    FranklV22YZB21K3Mean.aE,FranklV22YZB21K3Mean.w2,FranklV22YZB21K3Mean.w3,
    FranklV22YZB21K3Mean.z,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.s,
    FranklV22YZB21K3Mean.c,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,
    add,sub,mul,div,h,l,opR,FranklV22ShiftLateScalar.h_eq_bin,
    ←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold entropySlope calibration sourceA sourceS
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  <;> ring

theorem literal_D1_center {u q : ℝ} : val u q D1E=D1 (q^2) := by
  unfold D1E D1
  simp only [val,FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.o,
    FranklV22YZB21K3Mean.l,FranklV22YZB21K3Mean.c,add,sub,mul,div,opR]
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  <;> ring

theorem literal_scaled_derivative {u q : ℝ} (U : u∈Ioo (0:ℝ) 1)
    (Q : q∈Icc (0.700:ℝ) 0.800) : val u q directE=(u^2)^2*remD q (u^2) := by
  unfold directE
  simp only [add,sub,mul,l,pE,val,opR,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.o,
    FranklV22YZB21K3Mean.c,Rat.cast_zero,Rat.cast_one]
  rw [literal_W1 U Q,literal_WE U Q,literal_phi0 Q,literal_G1 Q,literal_D1_center]
  have L : val u q lam=lambda5 q := by
    unfold lam lambda5
    simp only [val,c,FranklV22YZB21K3Mean.q,add,mul,sub,opR]
    norm_num
  rw [L]
  unfold remD edgeAnchorD GH5D
  have PN : u^2≠0 := pow_ne_zero _ U.1.ne'
  have QN : q≠0 := by linarith [Q.1]
  unfold D1
  field_simp [PN,U.1.ne',QN]
  <;> ring

def tile (U Q : QInterval) : Bool :=
  match fastCentered directE U Q with
  | none => false
  | some J => decide (0<J.lo)

def cover : ℕ→QInterval→QInterval→Bool
  | 0,U,Q=>tile U Q
  | n+1,U,Q=>tile U Q ||
    if U.hi-U.lo≤Q.hi-Q.lo then cover n U (left Q) && cover n U (right Q)
    else cover n (left U) Q && cover n (right U) Q

theorem tile_sound {U Q : QInterval} {u q : ℝ}
    (HU : Holds U u) (HQ : Holds Q q) (UR : u∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (H : tile U Q=true) : 0<remD q (u^2) := by
  unfold tile at H
  cases E : fastCentered directE U Q with
  | none => simp [E] at H
  | some J =>
    have B : 0<J.lo := by simpa [E] using H
    have A := (Rat.cast_pos.mpr B).trans_le (fastCentered_sound directE U Q E HU HQ).1
    rw [literal_scaled_derivative UR QR] at A
    exact pos_of_mul_pos_right A (sq_nonneg _)

theorem cover_sound (n : ℕ) {U Q : QInterval} {u q : ℝ}
    (HU : Holds U u) (HQ : Holds Q q) (UR : u∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (H : cover n U Q=true) : 0<remD q (u^2) := by
  induction n generalizing U Q with
  | zero => exact tile_sound HU HQ UR QR H
  | succ n ih =>
    rw [cover] at H
    rcases Bool.or_eq_true_iff.mp H with A|B
    · exact tile_sound HU HQ UR QR A
    split at B
    · obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
      rcases box_cases HQ with X|X
      · exact ih HU X A
      · exact ih HU X C
    · obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
      rcases box_cases HU with X|X
      · exact ih X HQ A
      · exact ih X HQ C

end FranklV22YZB22K5UpperDirectDerivative
#print axioms FranklV22YZB22K5UpperDirectDerivative.literal_scaled_derivative
#print axioms FranklV22YZB22K5UpperDirectDerivative.cover_sound
