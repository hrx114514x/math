import Suite.FranklV22YZB23K6CommonCurvature
import Suite.FranklV22YZEarlyDirectedFull
import Suite.FranklV22YZB22K4ContactProgram
import Suite.FranklV22YZLateActualRateBranchJet
namespace FranklV22YZB23K6ActualU2
open Real Set
open FranklV22YZB23K6CommonCurvature (U2 rho root2 g1 g2)
open FranklV22YZB23K6CommonBranch (g)
open FranklV22YZB23K6Moment (gamma1 gamma2 a2)
open FranklV22YZB23K6Reciprocal (a1)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZB22Support (GH4 slopeG baseG coeff4)
open FranklV22YZB22K4Endpoint (literal_endpoint_ast marginE phi0E G0E G1E p0)
open FranklV22YZB22K4ContactProgram (enclose enclose_sound)
open FranklV22YZB21K3Mean (E val add sub mul div c o z q m s aE l h w2 w3)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZB18LiteralIdentity (M)
open FranklV22YZB21K3CompactProgram (dhE)
open FranklV22YZLateS30RawAccount (originalB originalK originalL originalR)
open FranklV22YZEarlyRawTransfer (sourceA sourceT sourceS sourceΓ sourceθ sourceν)
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZEarlyDirectedFull (left right box_cases)
local infixl:65 " +. " => add
local infixl:65 " -. " => sub
local infixl:70 " *. " => mul
local infixl:70 " /. " => div
set_option maxHeartbeats 2600000

theorem literal_G1_wide {r q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) : val r q G1E=slopeG q := by
  have QR := Q
  have E (p : ℝ) : val p q marginE =
      -val r q phi0E - (val r q G0E+val r q G1E*(p-q^2)-coeff4 q*(p-q^2)^2) := by
    have A : val p q phi0E=val r q phi0E := rfl
    have B : val p q G0E=val r q G0E := rfl
    have C : val p q G1E=val r q G1E := rfl
    simp only [marginE,p0,add,sub,mul,FranklV22YZB21K3Mean.m,
      FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.c,val,opR,A,B,C,Rat.cast_zero,zero_sub]
    unfold coeff4
    norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  have A := literal_endpoint_ast (p:=q^2) QR
  have B := literal_endpoint_ast (p:=q^2+1) QR
  rw [E] at A B
  unfold GH4 at A B
  have H : q^2+1-q^2=1 := by ring
  simp only [sub_self,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_zero] at A
  simp only [H,one_pow,mul_one] at B
  linarith only [A,B]


def N (p : E) := (c 0 -. l (o -. p)) /. E.sq p
def A2 (p : E) := z *. N p /. p -. o /. ((o -. p) *. E.sq p)
def K : E := dhE (E.sq s) -.
  dhE (c ((1/2-(0.6112:ℚ)^2)/(0.6112-(0.6112:ℚ)^2)-0.014) *. s +.
    (o -. c ((1/2-(0.6112:ℚ)^2)/(0.6112-(0.6112:ℚ)^2)-0.014)) *. E.sq s)
def gE (y : E) := h (E.sq y) /. E.sq y -. K
def M0 := c (257363/27800) -. aE
def L0 := c 2.12392
def rhoE := z *. q *. ((M0 +. L0) *. N p0 -. G1E) /. N q
def xE := q +. m
def ratioE := gE q /. gE xE
def rootPayE :=
  let x := xE
  let gg1 := z *. x *. N (E.sq x)
  let gg2 := c 4 *. E.sq x *. A2 (E.sq x) -. z *. N (E.sq x)
  L0 *. (gg2 -. E.sq gg1 /. (z *. gE x))
def baseE :=
  let x := xE
  z *. p0 *. (M0 *. A2 (q *. x) -. z *. (c 0.25 +. c 6.5 *. (q -. c 0.629))) -. rhoE *. A2 x

theorem val_K (d q : ℝ) : val d q K=originalK := by
  unfold K originalK originalR sourceθ sourceS FranklV10MaskedCurvature.entropySlope
  norm_num [dhE,E.sq,sub,mul,add,l,o,c,s,val,opR,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]

theorem val_M (d q : ℝ) : val d q M0=M := by
  unfold M0 M originalB sourceA sourceT sourceν sourceΓ sourceS
  norm_num [aE,z,w2,w3,h,l,c,sub,mul,div,add,val,opR,
    FranklV22ShiftLateScalar.h_eq_bin,←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin,
    Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]

theorem val_N (d q : ℝ) (v : E) : val d q (N v)= -a1 (val d q v) := by
  simp [N,l,o,c,sub,div,val,opR,a1,neg_div]
theorem val_A2 (d q : ℝ) (v : E) : val d q (A2 v)=a2 (val d q v) := by
  simp only [A2,z,o,c,add,sub,mul,div,val,opR,val_N, a1,a2]
  simp only [Rat.cast_one,Rat.cast_ofNat,zero_sub,neg_div,neg_mul]
  rw [show (val d q v)^3=(val d q v)^2*val d q v by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
theorem val_g (d q : ℝ) (v : E) : val d q (gE v)=g (val d q v) := by
  simp only [gE,h,sub,div,val,opR,val_K,g,A0,
    FranklV22ShiftLateScalar.h_eq_bin,←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]

theorem val_rho {d q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) : val d q rhoE=rho q := by
  have L : val d q L0=originalL := by
    norm_num [L0,c,val,originalL,sourceT,sourceΓ,sourceS,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  simp only [rhoE,z,c,add,sub,mul,div,val,opR,val_N,val_M,L,literal_G1_wide Q,
    p0,FranklV22YZB21K3Mean.q]
  unfold rho gamma1
  ring_nf

theorem val_U2 {d q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800)
    (GQ : 0<g q) (GX : 0<g (q+d)) :
    val d q baseE + √(val d q ratioE)*val d q rootPayE=U2 q (q+d) := by
  have L : val d q L0=originalL := by
    norm_num [L0,c,val,originalL,sourceT,sourceΓ,sourceS,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  simp only [baseE,ratioE,rootPayE,xE,z,c,add,sub,mul,div,val,opR,val_A2,val_N,val_M,val_g,
    val_rho Q,L,p0,FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.m]
  unfold U2 gamma2 coeff4 root2 g1 g2
  rw [sqrt_div GQ.le]
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  have R : (√(g (q+d)))^2=g (q+d) := sq_sqrt GX.le
  rw [←R]
  field_simp [(sqrt_pos.mpr GX).ne']
  rw [←R]
  simp only [sqrt_sq (sqrt_nonneg _)]
  ring
end FranklV22YZB23K6ActualU2
#print axioms FranklV22YZB23K6ActualU2.val_U2

