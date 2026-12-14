import Suite.FranklV22YZB22K5EntropyContact
import Suite.FranklV22YZB22K4Endpoint
namespace FranklV22YZB22K5ContactProgram
open Real Set
open FranklV22YZB22Support (ell)
open FranklV22YZB22K5EntropyContact (lambda5 D2)
open FranklV22YZB22K4Contact (edgeAnchorDD)
open FranklV22YZB22K4Endpoint (lambdaE phi0E)
open FranklV22YZB21K3CompactProgram (dhE actual_calibrated_slope_formula)
open FranklV22YZB21K3Mean (E val jet jet_sound add sub mul div h l c m q o z w2 w3 aE)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZEarlyActualJet (Jet)
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed)
open FranklV22YZB18LiteralIdentity (W K0)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18CalibratedCountEndpoints (ellAt calibration actual_calibrated_zero_count)
open FranklV22YZB18SlopePrice (edgeD)
open FranklV22YZB18CountConvexity (pt vv first W_first)
open FranklV22YZB19BranchJoin (true_edge_slope)
open FranklV22YZB19EdgeDerivative (edgeW edgeV edgeV_eq edgeSlope g1 zEdge zPrime edgeSecond B40 edge_interior)
open FranklV22YZLateB18CountInterface (edge)
open FranklV22YZEarlyRawTransfer (sourceS sourceA)
open FranklV10MaskedCurvature (entropySlope)
local infixl:65 " +. " => add
local infixl:65 " -. " => sub
local infixl:70 " *. " => mul
local infixl:70 " /. " => div
set_option maxHeartbeats 2300000

-- first variable is u=√p; second is the true fitted q.
def pE := E.sq m
def te := z *. m *. (o -. m)
def ve := z *. m /. (o +. m)
def ee := o /. m -. z
def zz (a : ℚ) := pE +. c a *. te
def zp (a : ℚ) := o +. c a *. ee
def guardE := w2 *. c (1/4) *. dhE (zz (1/4)) +.
  w3 *. c (1/8) *. dhE (zz (1/8)) -. aE *. dhE ve -. lambdaE
def WE := w2 *. h (zz (1/4)) +. w3 *. h (zz (1/8)) -.
  aE *. ((o -. pE) *. h ve) -. lambdaE *. te
def W1E := w2 *. (dhE (zz (1/4)) *. zp (1/4)) +.
  w3 *. (dhE (zz (1/8)) *. zp (1/8)) -.
  aE *. ((c 0 -. h ve) +. dhE ve *. (ee +. ve)) -. lambdaE *. ee
def W2E := aE *. E.sq (ee +. ve) /. ((o -. pE) *. ve *. (o -. ve)) -.
  w2 *. E.sq (zp (1/4)) /. (zz (1/4) *. (o -. zz (1/4))) -.
  w3 *. E.sq (zp (1/8)) /. (zz (1/8) *. (o -. zz (1/8))) -.
  guardE /. (z *. m *. pE)
def DNumE := E.sq pE /. (o -. pE) +. z *. l (o -. pE) +. z *. pE
def curvE := E.sq pE *. W2E -. z *. pE *. W1E +. z *. (WE -. phi0E) +.
  (c 0.505 +. c 2.25 *. (q -. c 0.700)) *. DNumE

theorem uEdge {u : ℝ} (U : u∈Ioo (0:ℝ) 1) : edge (u^2)=2*u*(1-u) := by
  unfold edge
  rw [sqrt_sq U.1.le]
  ring

theorem edge_guard_as_count {u q : ℝ} (U : u∈Ioo (0:ℝ) 1) :
    edgeD u-ell q=first (u^2) (ell q) (edge (u^2)) := by
  have P : u^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos U.1,pow_lt_one₀ U.1.le U.2 two_ne_zero⟩
  rw [←(W_first ⟨P.1.le,P.2⟩ (edge_interior P)).deriv,true_edge_slope P,sqrt_sq U.1.le]

theorem literal_guard_ast {u q : ℝ} (U : u∈Ioo (0:ℝ) 1) (Q : q∈Icc (0.700:ℝ) 0.800) :
    val u q guardE = edgeD u-ell q := by
  have S : sourceS∈Ioo (0:ℝ) 1 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have P : u^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos U.1,pow_lt_one₀ U.1.le U.2 two_ne_zero⟩
  rw [edge_guard_as_count U]
  unfold first
  change _ = 0.03*(1/4)*entropySlope (zEdge (1/4) (u^2))+
    0.97*(1/8)*entropySlope (zEdge (1/8) (u^2))-sourceA*entropySlope (edgeV (u^2))-ell q
  rw [edgeV_eq P,sqrt_sq U.1.le]
  unfold zEdge pt ell
  rw [uEdge U,actual_calibrated_slope_formula S V]
  simp only [val,guardE,zz,te,ve,pE,lambdaE,FranklV22YZB22K4Endpoint.t0,dhE,
    FranklV22YZB21K3Mean.aE,FranklV22YZB21K3Mean.w2,FranklV22YZB21K3Mean.w3,
    FranklV22YZB21K3Mean.z,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.s,
    FranklV22YZB21K3Mean.c,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,
    add,sub,mul,div,h,FranklV22YZB21K3Mean.l,opR,FranklV22ShiftLateScalar.h_eq_bin,
    ←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold entropySlope calibration sourceA sourceS
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]

theorem literal_curv_ast {u q : ℝ} (U : u∈Ioo (0:ℝ) 1) (Q : q∈Icc (0.700:ℝ) 0.800) :
     val u q curvE = (u^2)^3*(edgeAnchorDD q (u^2)+lambda5 q*D2 (u^2)) := by
  have S : sourceS∈Ioo (0:ℝ) 1 := by norm_num [sourceS]
  have V : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have P : u^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos U.1,pow_lt_one₀ U.1.le U.2 two_ne_zero⟩
  have F0 := (actual_calibrated_zero_count sourceS q 0 S V (by norm_num)).1
  let p := u^2
  have PN : p≠0 := P.1.ne'
  have H :
      p^3*(edgeAnchorDD q p+lambda5 q*D2 p) =
      p^2*(B40 p+(edgeD (√p)-ell q)*edgeSecond p)-2*p*g1 (ell q) p+
        2*(edgeW (ell q) p-φ (ell q) 0)+lambda5 q*(p^2/(1-p)+2*log (1-p)+2*p) := by
    unfold edgeAnchorDD D2
    have Z : 1-p≠0 := (sub_pos.mpr P.2).ne'
    field_simp [PN,Z]
    <;> ring
  rw [H]
  dsimp only [p]
  rw [sqrt_sq U.1.le]
  have DG := literal_guard_ast U Q
  simp only [curvE,DNumE,W2E,mul,sub,add,div,val,opR]
  rw [DG]
  unfold B40 edgeW g1 zPrime zEdge pt
  rw [edgeV_eq P,sqrt_sq U.1.le,uEdge U]
  unfold edgeSlope edgeSecond ell
  rw [sqrt_sq U.1.le,←F0,actual_calibrated_slope_formula S V]
  simp only [val,WE,W1E,zz,zp,te,ve,ee,pE,phi0E,lambdaE,FranklV22YZB22K4Endpoint.t0,dhE,
    FranklV22YZB21K3Mean.aE,FranklV22YZB21K3Mean.w2,FranklV22YZB21K3Mean.w3,
    FranklV22YZB21K3Mean.z,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.s,
    FranklV22YZB21K3Mean.c,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,
    add,sub,mul,div,h,FranklV22YZB21K3Mean.l,opR,FranklV22ShiftLateScalar.h_eq_bin,
    ←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold lambda5 W K0 entropySlope calibration sourceA sourceS
  rw [show 2*u*(1-u)/(1-u^2)=2*u/(1+u) by
    field_simp [(sub_pos.mpr P.2).ne',show 1+u≠0 by linarith [U.1]]
    <;> ring]
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  left
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def enclose (A : E) (U Q : QInterval) : Option QInterval :=
  (jet (liftSeeds U 0) (liftSeeds Q 0) A).map Jet.val

theorem enclose_sound {A : E} {U Q J : QInterval}
    (H : enclose A U Q=some J) {u q : ℝ} (HU : Holds U u) (HQ : Holds Q q) :
    Holds J (val u q A) := by
  unfold enclose at H
  cases E : jet (liftSeeds U 0) (liftSeeds Q 0) A with
  | none => simp [E] at H
  | some V =>
    have JJ : V.val=J := Option.some.inj (by simpa [E] using H)
    have K := (jet_sound (fixed_seed HU (0:ℝ)) (fixed_seed HQ 0) A E).1
    exact JJ ▸ K

def good (A : E) (U Q : QInterval) : Bool :=
  match enclose A U Q with
  | none => false
  | some J => decide (0<J.lo)
def pass (U Q : QInterval) : Bool := good guardE U Q && good curvE U Q
def mid (X : QInterval) := (X.lo+X.hi)/2
def tile : ℕ→QInterval→QInterval→Bool
  | 0,U,Q => pass U Q
  | n+1,U,Q => pass U Q || (tile n ⟨U.lo,mid U⟩ Q && tile n ⟨mid U,U.hi⟩ Q)

theorem good_sound {A : E} {U Q : QInterval} (H : good A U Q=true)
    {u q : ℝ} (HU : Holds U u) (HQ : Holds Q q) :
    0<val u q A := by
  unfold good at H
  cases E : enclose A U Q with
  | none => simp [E] at H
  | some J =>
    have B : 0<J.lo := by simpa [E] using H
    exact (Rat.cast_pos.mpr B).trans_le (enclose_sound E HU HQ).1

theorem tile_sound (n : ℕ) (U Q : QInterval) (H : tile n U Q=true)
    {u q : ℝ} (HU : Holds U u) (HQ : Holds Q q)
    (UR : u∈Ioo (0:ℝ) 1) (QR : q∈Icc (0.700:ℝ) 0.800) :
    ell q<edgeD u ∧ 0<edgeAnchorDD q (u^2)+lambda5 q*D2 (u^2) := by
  have P (U : QInterval) (HU : Holds U u) (C : pass U Q=true) :
      ell q<edgeD u ∧ 0<edgeAnchorDD q (u^2)+lambda5 q*D2 (u^2) := by
    obtain ⟨G,D⟩ := Bool.and_eq_true_iff.mp C
    have G' := good_sound G HU HQ
    have D' := good_sound D HU HQ
    rw [literal_guard_ast UR QR] at G'
    rw [literal_curv_ast UR QR] at D'
    exact ⟨sub_pos.mp G',pos_of_mul_pos_right D' (by positivity)⟩
  induction n generalizing U with
  | zero => exact P U HU H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with A|B
    · exact P U HU A
    obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp B
    by_cases C : u≤(mid U:ℝ)
    · exact ih ⟨U.lo,mid U⟩ L ⟨HU.1,C⟩
    · exact ih ⟨mid U,U.hi⟩ R ⟨(lt_of_not_ge C).le,HU.2⟩

end FranklV22YZB22K5ContactProgram
#print axioms FranklV22YZB22K5ContactProgram.literal_guard_ast
#print axioms FranklV22YZB22K5ContactProgram.literal_curv_ast
#print axioms FranklV22YZB22K5ContactProgram.tile_sound
