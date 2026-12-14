import Suite.FranklV22YZB23K7DirectEndpoint
import Suite.FranklV22YZB23K7HighCommon
import Suite.FranklV22YZB23K7ActualLowBlock
namespace FranklV22YZB23K7EndpointProgram
open Real Set
open FranklV22YZIntervals (QInterval Holds point point_ok)
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZB23K7DirectProgram
open FranklV22YZB23K7DirectEndpoint (actual_directV_at_one)
open FranklV22YZB23K7Direct (A H1 H12 directV square_legal)
open FranklV22YZB23K7HighCommon (actual_high_common)
open FranklV22YZB23K6ActualU2 (gE val_g L0 M0 val_M N val_N rhoE val_rho K val_K)
open FranklV22YZB23K6CommonBranch (g common)
open FranklV22YZB23K6CommonCurvature (U rho)
open FranklV22YZB23K6Reciprocal (R z a1 log_neg')
open FranklV22YZB23K6Moment (H gamma_split)
open FranklV22YZB23K6ActualQuotient (V w)
open FranklV22YZB23K7ActualLowBlock (literal_intercept)
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZLateS30RawAccount (originalL originalK)
open FranklV22YZB20ActualCommon (original_common_k_range actual_common_root_parameters tplus)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZB22K5EntropyContact (D_at_one)
open FranklV22YZB22Support (coeff4)
open FranklV22YZB23K6Head (C0 val_C0)
open FranklV22YZB18LiteralIdentity (M)
open FranklV22YZB22K4Endpoint (p0)
open FranklV22YZB21K3Mean (E val c q s o l)
open FranklV22YZEarlyActualJetProgram (opR)
local infixl:65 " +. " => FranklV22YZB21K3Mean.add
local infixl:65 " -. " => FranklV22YZB21K3Mean.sub
local infixl:70 " *. " => FranklV22YZB21K3Mean.mul
local infixl:70 " /. " => FranklV22YZB21K3Mean.div
set_option maxHeartbeats 2000000

def Zent := F0e q /. N q
def Rent := o -. o /. q +. Zent /. p0
def Vent := M0 -. Ae +. C0 -. c 2 *. He q +. He p0 -.
    c 2 *. Zent *. (H1e q -. q *. H1e p0) +. E.sq Zent *. H12e p0
def Cent := (E.sq s *. gE q -. K) /. s
def Uent := c 2 *. (M0 *. l q +. He p0 -. He q) +.
    L0 *. (Cent -. c 2 *. gE q) +. rhoE *. F0e q
def Score := c 0.000075 +. Uent -. we *. Vent /. Rent +. c 0.000010 *. Rent

theorem A0_one : A0 1=0 := by
  unfold A0 FranklV10MaskedConstants.bitEntropy FranklV10Coupling.entropyTerm
  simp
theorem val_F0 (d q : ℝ) (e : E) : val d q (F0e e)=A0 (val d q e) := by
  simp only [F0e,FranklV22YZB21K3Mean.h,FranklV22YZB21K3Mean.div,val,opR,A0,
    FranklV22ShiftLateScalar.h_eq_bin,←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
theorem val_Zent (d q : ℝ) : val d q Zent=z q 1 := by
  simp [Zent,FranklV22YZB21K3Mean.div,val_F0,val_N,val,opR,FranklV22YZB21K3Mean.q,z,A0_one,div_eq_mul_inv]
theorem val_Rent (d q : ℝ) : val d q Rent=R q 1 := by
  simp [Rent,R,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.div,
    val,opR,FranklV22YZB21K3Mean.q,p0,c,o,val_Zent]
theorem val_Vent {d q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) : val d q Vent=V q 1 := by
  have Q' : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have P1 : val d q E.q≠0 := Q'.1.ne'
  have P2 : val d q (E.sq E.q)≠0 := pow_ne_zero _ Q'.1.ne'
  rw [actual_directV_at_one Q']
  simp only [Vent,directV,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,
    val,opR,val_M,val_Ae Q,val_C0,val_He Q P1,val_He Q P2,val_H1e Q,val_H12e Q,c,p0,
    FranklV22YZB21K3Mean.q,val_Zent,one_pow,mul_one,one_mul]
  unfold H A
  rw [D_at_one]
  norm_num
theorem val_Cent {d q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) : val d q Cent=common q 1 := by
  have Q' : q∈Icc (0.629:ℝ) 0.800 := ⟨Q.1,by linarith [Q.2]⟩
  have T := (actual_common_root_parameters (m:=sourceS) (by norm_num [sourceS]) Q'
    (by norm_num [sourceS]; linarith [Q.1])).1
  have G : 0<g q := by
    change 0<sourceS*√(g q) at T
    exact sqrt_pos.mp (pos_of_mul_pos_right T (by norm_num [sourceS]))
  have E : g 1= -originalK := by simp [g,A0_one]
  have B : (1:ℝ)^2*g 1<sourceS^2*g q := by
    rw [E]
    norm_num
    exact (neg_nonpos.mpr original_common_k_range.1).trans_lt (mul_pos (by norm_num [sourceS]) G)
  rw [actual_high_common Q (by linarith [Q.2]) le_rfl,if_neg (not_le_of_gt B),E]
  simp only [Cent,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,FranklV22YZB21K3Mean.div,
    val,opR,s,c,val_g,val_K,FranklV22YZB21K3Mean.q,one_pow,one_mul,mul_one]
  norm_num [sourceS,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  ring
theorem val_Uent {d q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) : val d q Uent=U q 1 := by
  have QQ : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have Q' : q∈Icc (0.629:ℝ) 0.800 := ⟨Q.1,by linarith [Q.2]⟩
  have P1 : val d q E.q≠0 := QQ.1.ne'
  have P2 : val d q (E.sq E.q)≠0 := pow_ne_zero _ QQ.1.ne'
  have C : common q q=2*g q := FranklV22YZB20ExactContact.actual_B20_contact_at_fit
    (by norm_num [sourceS]) Q' (by norm_num [sourceS]; linarith [Q.1])
  simp only [Uent,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,
    val,opR,c,l,val_M,val_He Q' P1,val_He Q' P2,val_L0,val_Cent Q,val_g,val_rho Q',val_F0,
    FranklV22YZB21K3Mean.q,p0]
  unfold U
  rw [C,mul_one,gamma_split QQ,gamma_split (square_legal QQ),log_pow,A0_one]
  norm_num
  ring
theorem val_score {d q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) :
    val d q Score=0.000075+U q 1-w q*V q 1/R q 1+0.000010*R q 1 := by
  have Q' : q∈Icc (0.629:ℝ) 0.800 := ⟨Q.1,by linarith [Q.2]⟩
  simp only [Score,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,
    FranklV22YZB21K3Mean.div,val,opR,c,val_Uent Q,val_Vent Q',val_Rent,val_we]
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
end FranklV22YZB23K7EndpointProgram
#print axioms FranklV22YZB23K7EndpointProgram.val_score
