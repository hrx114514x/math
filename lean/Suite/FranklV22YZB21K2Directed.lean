import Suite.FranklV22YZB21ActualTwoRateFormula
import Suite.FranklV22YZLateOuterNumerator
import Suite.FranklV22YZEarlyActualJetSourceBridge

namespace FranklV22YZB21K2Directed
open Real Set
open FranklV22YZLateOuterNumerator (Expr c ab sb mb db lb hb S T G A realE jetE jetE_sound)
open FranklV22YZEarlyActualJet
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed moving_seed)
open FranklV22YZEarlyActualCenter (signed_line)
open FranklV22YZIntervals
open FranklV22YZB21ActualTwoRateFormula
open FranklV22YZEarlyRawTransfer (sourceS sourceA sourceT sourceΓ sourceν referenceDiff)
open FranklV22YZLateS30RawAccount (originalB originalL)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

local infixl:65 " +. " => ab
local infixl:65 " -. " => sb
local infixl:70 " *. " => mb
local infixl:70 " /. " => db

def one := c 1
def two := c 2
def qE : Expr := Expr.mean
def bE := Expr.sq (S /. qE)
def eE := S *. hb qE /. qE
def uE := bE *. hb (.sq qE)
def tE := two *. S *. qE /. (S +. qE)
def teE := two *. qE *. (one -. qE)
def alphaE := (one -. .sq S) *. hb (two *. S /. (one +. S)) -.
  bE *. (one -. .sq qE) *. hb (two *. qE /. (one +. qE)) -. (one -. bE) *. hb tE
def poolE (a : ℚ) :=
  bE *. hb (.sq qE +. c a *. teE) +. (one -. bE) *. hb (c a *. tE) -.
    hb (.sq S +. c (2*a) *. S *. (one -. S))
def sliceE :=
  (c (257363/27800) +. T *. G) *. (uE -. eE -. (hb (.sq S) -. hb S)) +.
  (one -. two *. A) *. (hb S -. eE) +.
  A *. (hb (.sq S) -. uE +. alphaE) +.
  c 0.03 *. poolE (1/4) +. c 0.97 *. poolE (1/8) +. c 0.00145

theorem sliceE_exact {q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) :
    realE q sliceE=S2 sourceS q := by
  have source : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
  have MQ : sourceS≤q := (show sourceS≤(0.629:ℝ) by norm_num [sourceS]).trans Q.1
  rw [original_B42_exact_two_rate source Q MQ]
  simp only [realE,sliceE,poolE,alphaE,teE,tE,uE,eE,bE,qE,two,one,
    FranklV22YZLateOuterNumerator.S,T,G,A,FranklV22YZLateOuterNumerator.mix,
    c,ab,sb,mb,db,lb,hb,FranklV22YZEarlyActualJetProgram.opR,
    FranklV22ShiftLateScalar.h_eq_bin,←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold pooledTwoRate α₂ live2 countOneEdge A0 FranklV22YZB18CalibratedCountEndpoints.calibration
    referenceDiff originalB originalL sourceA sourceν sourceΓ sourceT sourceS
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  ring

def midpoint (I : QInterval) : ℚ := (I.lo+I.hi)/2
def boxValue (I : QInterval) : Option QInterval := do
  let c := midpoint I
  let V ← jetE (liftSeeds (point c) 0) sliceE
  let D ← jetE (liftSeeds I 1) sliceE
  return add V.val (rmul D.der (sub I (point c)))

theorem boxValue_sound (I : QInterval) {X : QInterval} (B : boxValue I=some X)
    (q : ℝ) (HQ : Holds I q) : Holds X (realE q sliceE) := by
  have N : I.lo≤I.hi := by exact_mod_cast HQ.1.trans HQ.2
  let c := midpoint I
  have C : Holds I (c:ℝ) := by
    have H : I.lo≤c ∧ c≤I.hi := by
      dsimp [c,midpoint]
      constructor <;> linarith only [N]
    exact ⟨by exact_mod_cast H.1,by exact_mod_cast H.2⟩
  unfold boxValue at B
  cases HV : jetE (liftSeeds (point (midpoint I)) 0) sliceE with
  | none => simp [HV] at B
  | some V =>
    cases HD : jetE (liftSeeds I 1) sliceE with
    | none => simp [HV,HD] at B
    | some D =>
      simp [HV,HD] at B
      subst X
      have S := jetE_sound (fixed_seed (point_ok c) (0:ℝ)) sliceE HV
      obtain ⟨d,Hd,E⟩ := signed_line (fun q=>realE q sliceE) I D.der (c:ℝ) q C HQ fun z Z=>
        (jetE_sound (moving_seed Z) sliceE HD).2
      have LL := rmul_ok Hd (sub_ok HQ (point_ok c))
      rw [show realE q sliceE=realE (c:ℝ) sliceE+d*(q-(c:ℝ)) by linarith only [E]]
      exact add_ok S.1 LL

def threshold : ℚ := 0.000030894641
def pass (I : QInterval) : Bool :=
  match boxValue I with | some X => decide (threshold<X.lo) | none => false
def check : ℕ→QInterval→Bool
  | 0,I=>pass I
  | n+1,I=>pass I || (check n ⟨I.lo,midpoint I⟩ && check n ⟨midpoint I,I.hi⟩)

theorem pass_sound (I : QInterval) (B : pass I=true) (q : ℝ) (Q : Holds I q) :
    (threshold:ℝ)<realE q sliceE := by
  unfold pass at B
  cases E : boxValue I with
  | none => simp [E] at B
  | some X =>
    have L : threshold<X.lo := by simpa [E] using B
    exact ((Rat.cast_lt (K:=ℝ)).mpr L).trans_le (boxValue_sound I E q Q).1

theorem check_sound (n : ℕ) (I : QInterval) (OK : check n I=true)
    (q : ℝ) (HQ : Holds I q) : (threshold:ℝ)<realE q sliceE := by
  induction n generalizing I q with
  | zero => exact pass_sound I OK q HQ
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp OK with L|R
    · exact pass_sound I L q HQ
    · obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp R
      by_cases M : q≤((midpoint I:ℚ):ℝ)
      · exact ih _ L q ⟨HQ.1,M⟩
      · exact ih _ R q ⟨le_of_not_ge M,HQ.2⟩

def K2Box : QInterval := ⟨0.629,0.800⟩

theorem original_K2_base_slice_of_directed_check (B : check 16 K2Box = true)
    {q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) :
    (0.000030894641:ℝ)<S2 sourceS q := by
  have Q' : Holds K2Box q := by
    constructor
    · exact_mod_cast Q.1
    · exact_mod_cast Q.2
  have H := check_sound 16 K2Box B q Q'
  rw [sliceE_exact Q] at H
  simpa only [threshold,Rat.cast_ofScientific] using H

end FranklV22YZB21K2Directed
#print axioms FranklV22YZB21K2Directed.original_K2_base_slice_of_directed_check
