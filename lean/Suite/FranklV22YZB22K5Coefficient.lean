import Suite.FranklV22YZB22K5EntropyContact
import Suite.FranklV22YZB22K4Endpoint
import Suite.FranklV22YZB22K4ContactProgram
namespace FranklV22YZB22K5Coefficient
open Real Set
open FranklV22YZB22K5EntropyContact (coeff5 lambda5 D1)
open FranklV22YZB22Support (ell GH4 coeff4 slopeG baseG)
open FranklV22YZB22K4Endpoint (literal_endpoint_ast marginE phi0E G0E G1E p0)
open FranklV22YZB22K4ContactProgram (enclose enclose_sound)
open FranklV22YZB21K3Mean (E val add sub mul div c o z q aE l h)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZB18LiteralIdentity (M)
open FranklV22YZLateS30RawAccount (originalB)
open FranklV22YZEarlyRawTransfer (sourceA sourceT sourceS sourceΓ sourceν)
open FranklV22YZIntervals (QInterval Holds point point_ok)
local infixl:65 " +. " => add
local infixl:65 " -. " => sub
local infixl:70 " *. " => mul
local infixl:70 " /. " => div
set_option maxHeartbeats 1800000

theorem literal_G1 {r q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) : val r q G1E=slopeG q := by
  have QR : q∈Icc (0.629:ℝ) 0.800 := ⟨(by norm_num : (0.629:ℝ)≤0.700).trans Q.1,Q.2⟩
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

def lambdaE := c 0.505 +. c 2.25 *. (q -. c 0.700)
def D1E := ((c 0 -. l (o -. E.sq q)) -. E.sq q) /. E.sq (E.sq q)
def coefE := (c (257363/27800) -. aE +. lambdaE) /. z -. G1E -. lambdaE *. D1E

theorem literal_coefficient_ast {r q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) :
    val r q coefE=coeff5 q := by
  simp only [coefE,lambdaE,D1E,add,sub,mul,div,FranklV22YZB21K3Mean.q,
    FranklV22YZB21K3Mean.c,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.z,
    FranklV22YZB21K3Mean.aE,FranklV22YZB21K3Mean.w2,FranklV22YZB21K3Mean.w3,
    FranklV22YZB21K3Mean.l,h,val,opR,FranklV22ShiftLateScalar.h_eq_bin,
    ←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin,literal_G1 Q]
  unfold coeff5 lambda5 D1 M originalB sourceA sourceT sourceν sourceΓ sourceS
  norm_num [sourceS,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  <;> ring

def test (Q : QInterval) : Bool :=
  match enclose coefE (point 0) Q with
  | none => false
  | some J => decide ((5.82079:ℚ)<J.lo)

theorem test_sound {I : QInterval} (T : test I=true) {q : ℝ}
    (Q : q∈Icc (0.700:ℝ) 0.800) (H : Holds I q) : (5.82079:ℝ)<coeff5 q := by
  unfold test at T
  cases E : enclose coefE (point 0) I with
  | none => simp [E] at T
  | some J =>
    have C : (5.82079:ℚ)<J.lo := by simpa [E] using T
    have H0 : Holds (point 0) (0:ℝ) := by simpa using point_ok (0:ℚ)
    have Y := (enclose_sound E H0 H).1
    rw [literal_coefficient_ast Q] at Y
    have Z := ((Rat.cast_lt (K:=ℝ)).mpr C).trans_le Y
    simpa only [Rat.cast_ofScientific] using Z

end FranklV22YZB22K5Coefficient
#print axioms FranklV22YZB22K5Coefficient.test_sound
