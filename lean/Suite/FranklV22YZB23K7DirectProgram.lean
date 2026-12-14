import Suite.FranklV22YZB23K7Direct
import Suite.FranklV22YZB23K6Head
namespace FranklV22YZB23K7DirectProgram
open Set Real
open FranklV22YZB23K7Direct (A H1 H12 directV actual_directV)
open FranklV22YZB23K6Moment (H gamma_split)
open FranklV22YZB23K6CommonCurvature (U rho)
open FranklV22YZB23K6CommonBranch (common g)
open FranklV22YZB23K6Reciprocal (R z a1)
open FranklV22YZB23K6ActualQuotient (V w)
open FranklV22YZB23K6ActualU2 (val_M val_rho val_g val_N M0 L0 rhoE gE N literal_G1_wide)
open FranklV22YZB23K6Head (C0 val_C0)
open FranklV22YZB22K4Endpoint (G1E p0)
open FranklV22YZB22K5EntropyContact (D D1)
open FranklV22YZB21K3Mean (E val c m q s o l h)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateS30RawAccount (originalL originalR)
open FranklV22YZEarlyRawTransfer (sourceS sourceθ sourceΓ sourceT)
open FranklV22YZB18LiteralIdentity (M dh)
local infixl:65 " +. " => FranklV22YZB21K3Mean.add
local infixl:65 " -. " => FranklV22YZB21K3Mean.sub
local infixl:70 " *. " => FranklV22YZB21K3Mean.mul
local infixl:70 " /. " => FranklV22YZB21K3Mean.div
set_option maxHeartbeats 2000000

def D0e (p : E) := o +. (o -. p) *. l (o -. p) /. p
def D1e (p : E) := (c 0 -. l (o -. p) -. p) /. E.sq p
def Ae := G1E +. c 2 *. C0 *. p0
def He (p : E) := M0 *. D0e p -. Ae *. p +. C0 *. E.sq p
def H1e (p : E) := M0 *. D1e p -. Ae +. c 2 *. C0 *. p
def H12e (p : E) := M0 *. (o /. (o -. p) -. D1e p) -. Ae +. c 4 *. C0 *. p
def F0e (p : E) := h p /. p
def fe := F0e m -. F0e q
def ze := (c 0 -. fe) /. N q
def Re := o /. m -. o /. q +. ze /. p0
def Ve := He (E.sq m) -. c 2 *. He (q *. m) +. He p0 -.
    c 2 *. ze *. (m *. H1e (q *. m) -. q *. H1e p0) +. E.sq ze *. H12e p0
def Ue := c 2 *. (M0 *. (l q -. l m) +. He p0 -. He (q *. m)) -.
    c 2 *. L0 *. gE q -. rhoE *. fe
def we := o /. s -. o /. q
def de := c (( (1/2-(0.6112:ℚ)^2)/(0.6112-(0.6112:ℚ)^2)-0.014) /
    (1-((1/2-(0.6112:ℚ)^2)/(0.6112-(0.6112:ℚ)^2)-0.014))*0.50/2.12392)
def re := E.sq s *. gE q -. c 0.09 *. de

theorem val_Ae {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) : val x q Ae=A q := by
  simp [Ae,A,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.mul,
    val,opR,c,p0,FranklV22YZB21K3Mean.q,val_C0,literal_G1_wide Q]
theorem val_D0e {q x : ℝ} {v : E} (P : val x q v≠0) :
    val x q (D0e v)=D (val x q v) := by
  simp [D0e,D,P,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,
    FranklV22YZB21K3Mean.mul,FranklV22YZB21K3Mean.div,val,opR,c,o,l]
theorem val_D1e (q x : ℝ) (v : E) : val x q (D1e v)=D1 (val x q v) := by
  simp [D1e,D1,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.div,val,opR,c,o,l]
theorem val_He {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) {v : E} (P : val x q v≠0) :
    val x q (He v)=H q (val x q v) := by
  simp only [He,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,
    val,opR,val_M,val_D0e P,val_Ae Q,val_C0]
  unfold H A
  ring
theorem val_H1e {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) (v : E) :
    val x q (H1e v)=H1 q (val x q v) := by
  simp [H1e,H1,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,
    val,opR,val_M,val_D1e,val_Ae Q,val_C0,c]
theorem val_H12e {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) (v : E) :
    val x q (H12e v)=H12 q (val x q v) := by
  simp [H12e,H12,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,
    FranklV22YZB21K3Mean.mul,FranklV22YZB21K3Mean.div,val,opR,val_M,val_D1e,val_Ae Q,val_C0,c,o]
theorem val_fe (q x : ℝ) : val x q fe=A0 x-A0 q := by
  simp [fe,F0e,A0,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.div,
    FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,val,opR,h,
    FranklV22ShiftLateScalar.h_eq_bin,←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
theorem val_ze (q x : ℝ) : val x q ze=z q x := by
  simp [ze,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.div,
    FranklV22YZB21K3Mean.q,val,opR,c,val_fe,val_N,z,div_eq_mul_inv]
  ring
theorem val_Re (q x : ℝ) : val x q Re=R q x := by
  simp [Re,R,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.div,
    FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.m,val,opR,p0,o,c,val_ze]
theorem val_we (q x : ℝ) : val x q we=w q := by
  norm_num [we,w,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.div,
    FranklV22YZB21K3Mean.q,val,opR,s,o,c,sourceS,Rat.cast_ofScientific,Rat.cast_div]
theorem val_L0 (q x : ℝ) : val x q L0=originalL := by
  norm_num [L0,c,val,originalL,sourceT,sourceΓ,sourceS,Rat.cast_ofScientific,Rat.cast_div]
theorem val_de (q x : ℝ) : val x q de=dh := by
  norm_num [de,c,val,dh,originalL,originalR,sourceT,sourceΓ,sourceS,sourceθ,Rat.cast_ofScientific,Rat.cast_div]
theorem val_re (q x : ℝ) : val x q re=sourceS^2*g q-0.09*dh := by
  simp only [re,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,val,opR,val_g,val_de,
    FranklV22YZB21K3Mean.q,s,c]
  norm_num [sourceS,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]

theorem val_Ve {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) (X : x∈Ioo (0:ℝ) 1) :
    val x q Ve=V q x := by
  have QR : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have P1 : val x q (E.sq m)≠0 := pow_ne_zero _ X.1.ne'
  have P2 : val x q (E.op .mul E.q E.m)≠0 := mul_ne_zero QR.1.ne' X.1.ne'
  have P3 : val x q (E.sq E.q)≠0 := pow_ne_zero _ QR.1.ne'
  rw [actual_directV QR X]
  simp only [Ve,directV,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,
    val,opR,c,val_He Q P1,val_He Q P2,val_He Q P3,val_H1e Q,val_H12e Q,val_ze,
    FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.m,p0]
  norm_num [p0,val,FranklV22YZB21K3Mean.mul,opR]
  exact val_He Q (v:=E.sq E.m) P1

theorem val_Ue {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) (X : x∈Ioo (0:ℝ) 1) :
    val x q Ue=U q x-originalL*common q x := by
  have QR : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have P2 : val x q (E.op .mul E.q E.m)≠0 := mul_ne_zero QR.1.ne' X.1.ne'
  have P3 : val x q (E.sq E.q)≠0 := pow_ne_zero _ QR.1.ne'
  have C : q*x∈Ioo (0:ℝ) 1 := ⟨mul_pos QR.1 X.1,by nlinarith [mul_pos (sub_pos.mpr QR.2) X.1,X.2]⟩
  have SC : common q q=2*g q := FranklV22YZB20ExactContact.actual_B20_contact_at_fit
    (by norm_num [sourceS]) Q (by norm_num [sourceS]; linarith [Q.1])
  simp only [Ue,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,
    val,opR,c,l,val_He Q P2,val_He Q P3,val_rho Q,val_M,val_L0,val_g,val_fe,
    FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.m,p0]
  unfold U
  rw [SC,gamma_split C,gamma_split (FranklV22YZB23K7Direct.square_legal QR),
    log_mul QR.1.ne' X.1.ne',log_pow]
  norm_num [p0,val,FranklV22YZB21K3Mean.mul,opR]
  ring

end FranklV22YZB23K7DirectProgram
#print axioms FranklV22YZB23K7DirectProgram.val_Ve
#print axioms FranklV22YZB23K7DirectProgram.val_Ue

