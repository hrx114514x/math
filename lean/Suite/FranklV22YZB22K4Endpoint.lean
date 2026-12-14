import Suite.FranklV22YZB22Support
import Suite.FranklV22YZB21K3CompactProgram
namespace FranklV22YZB22K4Endpoint
open Real Set
open FranklV22YZB22Support
open FranklV22YZB39ActualSlope (G anchored)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18LiteralIdentity (W K0)
open FranklV22YZB18CalibratedCountEndpoints (ellAt calibration actual_calibrated_zero_count)
open FranklV22YZB19ActualCalibrationWindow (original_B19_calibration_window)
open FranklV22YZB21ActualCountFitContact (original_calibrated_count_fit_edge_contact)
open FranklV22YZB19EdgeDerivative (g1 edgeV edgeV_eq edgeSlope zEdge zPrime)
open FranklV22YZB18CountConvexity (pt)
open FranklV22YZLateB18CountInterface (edge)
open FranklV22YZEarlyRawTransfer (sourceS sourceA)
open FranklV10MaskedCurvature (entropySlope)
open FranklV22YZB21K3CompactProgram (dhE actual_calibrated_slope_formula)
open FranklV22YZB21K3Mean (E val jet jet_sound add sub mul div h l c m q s o z w2 w3 aE)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZEarlyActualJet (Jet)
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed)
local infixl:65 " +. " => add
local infixl:65 " -. " => sub
local infixl:70 " *. " => mul
local infixl:70 " /. " => div
set_option maxHeartbeats 1800000

def p0 := E.sq q
def t0 := z *. s *. q /. (s +. q)
def te := z *. q *. (o -. q)
def ve := z *. q /. (o +. q)
def ee := o /. q -. z
def zz (a : ℚ) := p0 +. c a *. te
def lambdaE := w2 *. c (1/4) *. dhE (c (1/4) *. t0) +.
  w3 *. c (1/8) *. dhE (c (1/8) *. t0) -. aE *. dhE t0
def phi0E := w2 *. h (c (1/4) *. t0) +. w3 *. h (c (1/8) *. t0) -.
  aE *. h t0 -. lambdaE *. t0
def phiFitE := w2 *. h (zz (1/4)) +. w3 *. h (zz (1/8)) -.
  aE *. ((o -. p0) *. h ve) -. lambdaE *. te
def phipFitE :=
  w2 *. (dhE (zz (1/4)) *. (o +. c (1/4) *. ee)) +.
  w3 *. (dhE (zz (1/8)) *. (o +. c (1/8) *. ee)) -.
  aE *. ((c 0 -. h ve) +. dhE ve *. (ee +. ve)) -. lambdaE *. ee
def G0E := (phiFitE -. phi0E) /. p0
def G1E := (phipFitE -. G0E) /. p0
def marginE :=
  c 0 -. phi0E -. (G0E +. G1E *. (m -. p0) -.
    (c 0.25 +. c 6.5 *. (q -. c 0.629)) *. E.sq (m -. p0))

theorem literal_endpoint_ast {p q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) :
    val p q marginE= -φ (ell q) 0-GH4 q p := by
  have M : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
  have S : sourceS∈Ioo (0:ℝ) 1 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have PP : q^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos V.1,pow_lt_one₀ V.1.le V.2 two_ne_zero⟩
  have F0 := (actual_calibrated_zero_count sourceS q 0 S V (by norm_num)).1
  have FP := original_calibrated_count_fit_edge_contact M Q
  unfold GH4 slopeG baseG G anchored ell
  rw [←F0,FP]
  unfold g1
  rw [edgeV_eq PP]
  simp only [zEdge,zPrime,edgeSlope,pt,sqrt_sq V.1.le]
  have E : edge (q^2)=2*q*(1-q) := by unfold edge; rw [sqrt_sq V.1.le]; ring
  rw [E,actual_calibrated_slope_formula S V]
  simp only [val,marginE,G0E,G1E,phiFitE,phi0E,phipFitE,lambdaE,ee,p0,zz,t0,te,ve,dhE,
    FranklV22YZB21K3Mean.aE,FranklV22YZB21K3Mean.w2,FranklV22YZB21K3Mean.w3,
    FranklV22YZB21K3Mean.z,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.s,
    FranklV22YZB21K3Mean.c,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,
    add,sub,mul,div,h,l,opR,FranklV22ShiftLateScalar.h_eq_bin,
    ←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold coeff4 W K0 entropySlope calibration sourceA sourceS
  rw [show 2*q*(1-q)/(1-q^2)=2*q/(1+q) by
    field_simp [(sub_pos.mpr PP.2).ne',show 1+q≠0 by linarith [V.1]]
    <;> ring]
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]

def endpointBox (P Q : QInterval) : Option QInterval :=
  (jet (liftSeeds P 0) (liftSeeds Q 0) marginE).map Jet.val

theorem endpointBox_sound {P Q J : QInterval} (H : endpointBox P Q=some J)
    {p q : ℝ} (HP : Holds P p) (HQ : Holds Q q) (QR : q∈Icc (0.629:ℝ) 0.800) :
    Holds J (-φ (ell q) 0-GH4 q p) := by
  unfold endpointBox at H
  cases E : jet (liftSeeds P 0) (liftSeeds Q 0) marginE with
  | none => simp [E] at H
  | some V =>
    have JJ : V.val=J := Option.some.inj (by simpa [E] using H)
    have K := (jet_sound (fixed_seed HP (0:ℝ)) (fixed_seed HQ 0) marginE E).1
    change Holds V.val (val p q marginE) at K
    rw [JJ,literal_endpoint_ast QR] at K
    exact K

def pass4 (P Q : QInterval) : Bool :=
  match endpointBox P Q with
  | none => false
  | some J => decide (0<J.lo)

theorem endpoint_certificate_sound {P Q : QInterval} (OK : pass4 P Q=true)
    {p q : ℝ} (HP : Holds P p) (HQ : Holds Q q)
    (PR : p∈Ioc (0:ℝ) 1) (QR : q∈Icc (0.629:ℝ) 0.800) :
    GH4 q p < G sourceS q p := by
  unfold pass4 at OK
  cases E : endpointBox P Q with
  | none => simp [E] at OK
  | some J =>
    have J0 : 0<J.lo := by simpa [E] using OK
    have B := (Rat.cast_pos.mpr J0).trans_le (endpointBox_sound E HP HQ QR).1
    have M : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
    have L := original_B19_calibration_window M QR
    have H := anchorG_antitone ⟨L.1.le,L.2.le⟩ PR.1 PR.2 (le_refl (1:ℝ))
    change (φ (ell q) 1-φ (ell q) 0)/1≤G sourceS q p at H
    rw [exact_right_envelope,zero_sub,div_one] at H
    linarith only [B,H]

end FranklV22YZB22K4Endpoint
#print axioms FranklV22YZB22K4Endpoint.endpoint_certificate_sound
