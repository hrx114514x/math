import Suite.FranklV22YZB23K7HighCommon
import Suite.FranklV22YZB23K7ActualLowBlock
namespace FranklV22YZB23K7HighUpper
open Real Set
open FranklV22YZIntervals
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZB23K7DirectProgram
open FranklV22YZB23K7HighCommon (actual_high_common)
open FranklV22YZB23K6ActualU2 (gE val_g L0)
open FranklV22YZB23K6CommonBranch (g common)
open FranklV22YZB23K6CommonCurvature (U)
open FranklV22YZB23K6Reciprocal (R)
open FranklV22YZB23K6ActualQuotient (V w)
open FranklV22YZB23K7ActualLowBlock (literal_intercept)
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZLateS30RawAccount (originalL)
open FranklV22YZB21K3Mean (E val c m q s)
open FranklV22YZEarlyActualJetProgram (opR)
local infixl:65 " +. " => FranklV22YZB21K3Mean.add
local infixl:65 " -. " => FranklV22YZB21K3Mean.sub
local infixl:70 " *. " => FranklV22YZB21K3Mean.mul
local infixl:70 " /. " => FranklV22YZB21K3Mean.div
set_option maxHeartbeats 1850000

def guardE := E.sq s *. gE q -. E.sq m *. gE m
def upperE := (E.sq s *. gE q +. E.sq m *. gE m) /. (s *. m)
def scoreE := c 0.000075 +. Ue +. L0 *. upperE -. we *. Ve /. Re +. c 0.000010 *. Re

theorem val_guardE (q x : ℝ) : val x q guardE=sourceS^2*g q-x^2*g x := by
  simp only [guardE,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,val,opR,val_g,
    FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.m,s,c]
  norm_num [sourceS,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]

theorem val_upperE (q x : ℝ) : val x q upperE=(x^2*g x+sourceS^2*g q)/(sourceS*x) := by
  simp only [upperE,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.mul,
    FranklV22YZB21K3Mean.div,val,opR,val_g,FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.m,s,c]
  norm_num [sourceS,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  ring

theorem val_scoreE {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) (X : x∈Ioo (0:ℝ) 1)
    (QX : q≤x) (G : 0<val x q guardE) :
    val x q scoreE=0.000075+U q x-w q*V q x/R q x+0.000010*R q x := by
  have Q' : q∈Icc (0.629:ℝ) 0.800 := ⟨Q.1,by linarith [Q.2]⟩
  rw [val_guardE] at G
  have H := actual_high_common Q QX X.2.le
  rw [if_neg (not_le_of_gt (sub_pos.mp G))] at H
  simp only [scoreE,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,
    FranklV22YZB21K3Mean.div,val,opR,c,val_Ue Q' X,val_L0,val_upperE,
    val_we,val_Ve Q' X,val_Re,←H]
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  ring

def pass (X Q : QInterval) : Bool :=
  match fastCentered guardE X Q, fastCentered scoreE X Q with
  | some G,some B => decide (0<G.lo ∧ (0.000000047323:ℚ)<B.lo)
  | _,_ => false

theorem pass_sound {X Q : QInterval} {x q : ℝ} (HX : Holds X x) (HQ : Holds Q q)
    (QR : q∈Icc (0.629:ℝ) 0.700) (XR : x∈Ioo (0:ℝ) 1) (QX : q≤x)
    (P : pass X Q=true) :
    (0.000000047323:ℝ)<S2 sourceS q/sourceS^2-0.000010*w q+
      U q x-w q*V q x/R q x+0.000010*R q x := by
  unfold pass at P
  cases E : fastCentered guardE X Q with
  | none => simp [E] at P
  | some G =>
    cases H : fastCentered scoreE X Q with
    | none => simp [E,H] at P
    | some B =>
      rw [E,H,decide_eq_true_eq] at P
      have M := (fastCentered_sound guardE X Q E HX HQ).1
      have L := (fastCentered_sound scoreE X Q H HX HQ).1
      rw [val_scoreE QR XR QX ((Rat.cast_pos.mpr P.1).trans_le M)] at L
      have K := ((Rat.cast_lt (K:=ℝ)).mpr P.2).trans_le L
      norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat] at K
      linarith only [K,literal_intercept QR]
end FranklV22YZB23K7HighUpper
#print axioms FranklV22YZB23K7HighUpper.pass_sound
