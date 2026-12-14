import Suite.FranklV22YZB23K6ActualU2
import Suite.FranklV22YZFastJet
namespace FranklV22YZB23K6SmallTailConstants
open Set Real
open FranklV22YZIntervals
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZB21K3Mean (E val c q l)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZB23K6ActualU2 (rhoE val_rho val_M val_g M0 L0 gE)
open FranklV22YZB23K6CommonCurvature (rho)
open FranklV22YZB23K6CommonBranch (g)
open FranklV22YZLateS30RawAccount (originalL)
open FranklV22YZEarlyRawTransfer (sourceT sourceΓ sourceS)
open FranklV22YZB18LiteralIdentity (M)
open FranklV22YZEarlyDirectedFull (left right box_cases)
local infixl:65 " -. " => FranklV22YZB21K3Mean.sub
local infixl:70 " *. " => FranklV22YZB21K3Mean.mul

def energyRate : E := c 2 *. M0 -. rhoE
def energyLog : E := c 2 *. M0 *. l q
def commonPrice : E := c 2 *. L0 *. gE q
def okBox (f : E) (lo hi : ℚ) (Q : QInterval) : Bool :=
  match fastCentered f (point 0) Q with
  | none => false
  | some J => decide (lo<J.lo ∧ J.hi<hi)
theorem okSound {f : E} {lo hi : ℚ} {Q : QInterval} {q : ℝ} (H : Holds Q q)
    (P : okBox f lo hi Q=true) : (lo:ℝ)<val 0 q f ∧ val 0 q f<(hi:ℝ) := by
  unfold okBox at P
  cases E : fastCentered f (point 0) Q with
  | none => simp [E] at P
  | some J =>
    rw [E,decide_eq_true_eq] at P
    have F := fastCentered_sound f (point 0) Q E (point_ok 0) H
    norm_num at F
    exact ⟨(by exact_mod_cast P.1 : (lo:ℝ)<(J.lo:ℝ)).trans_le F.1,
      F.2.trans_lt (by exact_mod_cast P.2 : (J.hi:ℝ)<(hi:ℝ))⟩
def pass (Q : QInterval) : Bool :=
  okBox rhoE 0 22 Q && okBox energyRate (-6) 100 Q &&
    okBox energyLog (-9) 100 Q && okBox commonPrice (-100) 10 Q
def cover : ℕ→QInterval→Bool
  | 0,Q => pass Q
  | n+1,Q => pass Q || (cover n (left Q) && cover n (right Q))
theorem cover_sound (n : ℕ) {Q : QInterval} {q : ℝ} (HQ : Holds Q q)
    (QR : q∈Icc (0.629:ℝ) 0.800) (OK : cover n Q=true) :
    0<rho q ∧ rho q<22 ∧ -6<2*M-rho q ∧ -9<2*M*log q ∧ 2*originalL*g q<10 := by
  have P {Q : QInterval} (HQ : Holds Q q) (A : pass Q=true) :
      0<rho q ∧ rho q<22 ∧ -6<2*M-rho q ∧ -9<2*M*log q ∧ 2*originalL*g q<10 := by
    obtain ⟨⟨⟨R,C⟩,P⟩,N⟩ := by simpa only [pass,Bool.and_eq_true] using A
    have S := okSound HQ R
    have E := (okSound HQ C).1
    have L := (okSound HQ P).1
    have G := (okSound HQ N).2
    have EL : val 0 q L0=originalL := by
      norm_num [L0,c,val,originalL,sourceT,sourceΓ,sourceS,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
    rw [val_rho QR] at S
    simp only [energyRate,energyLog,commonPrice,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,
      FranklV22YZB21K3Mean.q,c,l,val,opR,val_rho QR,val_M,val_g,EL] at E L G
    exact ⟨by exact_mod_cast S.1,by exact_mod_cast S.2,by exact_mod_cast E,by exact_mod_cast L,by exact_mod_cast G⟩
  induction n generalizing Q with
  | zero => exact P HQ OK
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp OK with A|A
    · exact P HQ A
    obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp A
    rcases box_cases HQ with B|B
    · exact ih B L
    · exact ih B R
def Qb : QInterval := ⟨0.629,0.700⟩
theorem cert : cover 9 Qb=true := by native_decide
theorem actual_K6_small_tail_constants {q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) :
    0<rho q ∧ rho q<22 ∧ -6<2*M-rho q ∧ -9<2*M*log q ∧ 2*originalL*g q<10 := by
  have H : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  exact cover_sound 9 H ⟨Q.1,by linarith [Q.2]⟩ cert
end FranklV22YZB23K6SmallTailConstants
#print axioms FranklV22YZB23K6SmallTailConstants.actual_K6_small_tail_constants

