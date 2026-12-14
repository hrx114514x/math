import Suite.FranklV22YZB21K3Compact
set_option maxHeartbeats 1500000
namespace FranklV22YZB21K3CompactProgram
open Real Set
open FranklV22YZB21K3Mean (E val jet jet_sound add sub mul div h l c m q s o z w2 w3 aE thetaE rankE tE)
open FranklV22YZB21K3Compact (compactSlope constNum constPool rankSlope paidNumerator)
open FranklV22YZB18LiteralIdentity (β K0 W)
open FranklV22YZB18CalibratedCountEndpoints (calibration ellAt calibration_legal)
open FranklV22YZB18CountConvexity (W_first first pt vv)
open FranklV22YZEarlyRawTransfer (sourceS sourceA sourceθ sourceT sourceΓ sourceν rank referenceDiff)
open FranklV22YZLateS30RawAccount (originalB originalL)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedCurvature (entropySlope)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZEarlyActualJet (Jet)
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed)
local infixl:65 " +. " => add
local infixl:65 " -. " => sub
local infixl:70 " *. " => mul
local infixl:70 " /. " => div

def dhE (t : E) := l (o -. t) -. l t
def L := c 9.55 *. (z *. s -. o)
def B := c (257363/27800)
def betaE := B +. L -. (z *. aE -. o)
def poolConstE (a : ℚ) := h (s *. s +. c (2*a) *. s *. (o -. s)) -. h s
def numE := c 0.00145 -. (B +. L) *. (h (s *. s) -. h s) -.
  w2 *. poolConstE (1/4) -. w3 *. poolConstE (1/8)
def countZeroE := w2 *. h (c (1/4) *. tE) +. w3 *. h (c (1/8) *. tE) -. aE *. h tE
def countSlopeE :=
  w2 *. c (1/4) *. dhE (c (1/4) *. tE) +. w3 *. c (1/8) *. dhE (c (1/8) *. tE) -. aE *. dhE tE
def rankSlopeE :=
  dhE (thetaE *. m +. (o -. thetaE) *. .sq m) *. (thetaE +. z *. (o -. thetaE) *. m) -.
  thetaE *. dhE m -. z *. (o -. thetaE) *. m *. dhE (.sq m)
def m3 := m *. .sq m
def compactSlopeE :=
  (betaE *. (h q /. q) +. z *. aE *. l z) /. .sq m -.
  z *. (numE +. countZeroE) /. m3 +.
  (o /. .sq m -. o /. .sq q) *. countSlopeE *. (z *. .sq q /. .sq (m +. q)) +.
  L *. (rankSlopeE /. .sq m -. z *. (rankE m -. rankE s) /. m3)

theorem actual_calibrated_slope_formula {m q : ℝ} (M : m∈Ioo (0:ℝ) 1) (Q : q∈Ioo (0:ℝ) 1) :
    ellAt m q = 0.03*(1/4)*entropySlope ((1/4)*calibration m q)+
      0.97*(1/8)*entropySlope ((1/8)*calibration m q)-sourceA*entropySlope (calibration m q) := by
  have T := calibration_legal M Q
  have H := W_first (ell:=0) (by norm_num : (0:ℝ)∈Ico 0 1)
    (t:=calibration m q) (by simpa using T)
  have WK : W 0 0=K0 0 := by funext t; simp [W]
  rw [WK] at H
  unfold ellAt
  simp only [H.deriv,first,pt,vv,zero_add,sub_zero,div_one]

theorem actual_compact_derivative_program {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) :
    val m q compactSlopeE=compactSlope m q := by
  have M' : m∈Ioo (0:ℝ) 1 := ⟨by linarith [M.1],by linarith [M.2]⟩
  have Q' : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  unfold compactSlope
  rw [actual_calibrated_slope_formula M' Q']
  simp only [val,compactSlopeE,m3,rankSlopeE,countSlopeE,countZeroE,numE,poolConstE,betaE,L,B,dhE,
    FranklV22YZB21K3Mean.tE,FranklV22YZB21K3Mean.rankE,FranklV22YZB21K3Mean.thetaE,
    FranklV22YZB21K3Mean.aE,FranklV22YZB21K3Mean.w2,FranklV22YZB21K3Mean.w3,
    FranklV22YZB21K3Mean.z,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.s,
    FranklV22YZB21K3Mean.c,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,
    add,sub,mul,div,h,l,opR,FranklV22ShiftLateScalar.h_eq_bin,
    ←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold constNum constPool rankSlope A0 K0 β originalB originalL
    entropySlope rank calibration referenceDiff sourceθ sourceA sourceν sourceΓ sourceT sourceS
  norm_num [sourceS,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  apply sub_eq_zero.mp
  ring_nf
  rw [Real.log_pow]
  ring

def paidE :=
  m *. (betaE *. (h q /. q) +. z *. aE *. l z) -. z *. (numE +. countZeroE) +.
  z *. m *. countSlopeE *. (q -. m) /. (m +. q) +.
  L *. (m *. rankSlopeE -. z *. (rankE m -. rankE s)) -. c 5.90174328 *. m3

theorem actual_paid_derivative_program {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) :
    val m q paidE=paidNumerator m q := by
  have M' : m∈Ioo (0:ℝ) 1 := ⟨by linarith [M.1],by linarith [M.2]⟩
  have Q' : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  unfold paidNumerator
  rw [actual_calibrated_slope_formula M' Q']
  simp only [val,paidE,m3,rankSlopeE,countSlopeE,countZeroE,numE,poolConstE,betaE,L,B,dhE,
    FranklV22YZB21K3Mean.tE,FranklV22YZB21K3Mean.rankE,FranklV22YZB21K3Mean.thetaE,
    FranklV22YZB21K3Mean.aE,FranklV22YZB21K3Mean.w2,FranklV22YZB21K3Mean.w3,
    FranklV22YZB21K3Mean.z,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.s,
    FranklV22YZB21K3Mean.c,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,
    add,sub,mul,div,h,l,opR,FranklV22ShiftLateScalar.h_eq_bin,
    ←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold constNum constPool rankSlope A0 K0 β originalB originalL
    entropySlope rank calibration referenceDiff sourceθ sourceA sourceν sourceΓ sourceT sourceS
  norm_num [sourceS,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  apply sub_eq_zero.mp
  ring_nf
  rw [Real.log_pow]
  ring

def paidBox (M Q : QInterval) : Option QInterval :=
  (jet (liftSeeds M 0) (liftSeeds Q 0) paidE).map Jet.val

theorem actual_paid_slope_range {M Q : QInterval} {J : QInterval}
    (H : paidBox M Q=some J) {m q : ℝ} (HM : Holds M m) (HQ : Holds Q q)
    (MP : m∈Icc (0.6112:ℝ) 0.640) (QP : q∈Icc (0.629:ℝ) 0.800) :
    Holds J (paidNumerator m q) := by
  unfold paidBox at H
  cases E : jet (liftSeeds M 0) (liftSeeds Q 0) paidE with
  | none => simp [E] at H
  | some V =>
    have JJ : V.val=J := Option.some.inj (by simpa [E] using H)
    have K := (jet_sound (fixed_seed HM (0:ℝ)) (fixed_seed HQ 0) paidE E).1
    change Holds V.val (val m q paidE) at K
    rw [JJ,actual_paid_derivative_program MP QP] at K
    exact K

def valueBox (M Q : QInterval) : Option QInterval :=
  (jet (liftSeeds M 0) (liftSeeds Q 0) compactSlopeE).map Jet.val

theorem actual_compact_slope_range {M Q : QInterval} {J : QInterval}
    (H : valueBox M Q=some J) {m q : ℝ} (HM : Holds M m) (HQ : Holds Q q)
    (MP : m∈Icc (0.6112:ℝ) 0.640) (QP : q∈Icc (0.629:ℝ) 0.800) :
    Holds J (compactSlope m q) := by
  unfold valueBox at H
  cases E : jet (liftSeeds M 0) (liftSeeds Q 0) compactSlopeE with
  | none => simp [E] at H
  | some V =>
    have JJ : V.val=J := Option.some.inj (by simpa [E] using H)
    have K := (jet_sound (fixed_seed HM (0:ℝ)) (fixed_seed HQ 0) compactSlopeE E).1
    change Holds V.val (val m q compactSlopeE) at K
    rw [JJ,actual_compact_derivative_program MP QP] at K
    exact K

end FranklV22YZB21K3CompactProgram
#print axioms FranklV22YZB21K3CompactProgram.actual_compact_slope_range

#print axioms FranklV22YZB21K3CompactProgram.actual_paid_slope_range
