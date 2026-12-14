import Suite.FranklV22YZB21ActualTwoRateFormula
import Suite.FranklV22YZLateOuterNumerator
import Suite.FranklV22YZEarlyActualJetSourceBridge

namespace FranklV22YZB21K3Mean
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet FranklV22YZEarlyActualJetProgram
open FranklV22YZEarlyOrientationTile (Op)
open FranklV22YZB21ActualTwoRateFormula
open FranklV22YZEarlyRawTransfer (sourceS sourceA sourceT sourceΓ sourceν sourceθ rank referenceDiff)
open FranklV22YZLateS30RawAccount (originalB originalL)
open FranklV22YZEarlyTangent (A0)

inductive E where
  | m | q | c (v : ℚ) | op (o : Op) (a b : E) | sq (a : E)

noncomputable def val (m q : ℝ) : E → ℝ
  | .m => m
  | .q => q
  | .c v => v
  | .op o a b => opR o (val m q a) (val m q b)
  | .sq a => (val m q a)^2

def jet (M Q : Jet) : E → Option Jet
  | .m => some M
  | .q => some Q
  | .c v => some (constJ v)
  | .op o a b => do
    let A ← jet M Q a
    let B ← jet M Q b
    opJ o A B
  | .sq a => (jet M Q a).map sqJ

theorem jet_sound {M Q J : Jet} {f g : ℝ → ℝ} {u : ℝ}
    (HM : Sem M f u) (HQ : Sem Q g u) (a : E) (H : jet M Q a=some J) :
    Sem J (fun t=>val (f t) (g t) a) u := by
  induction a generalizing J with
  | m => exact (Option.some.inj H) ▸ HM
  | q => exact (Option.some.inj H) ▸ HQ
  | c v => exact (Option.some.inj H) ▸ const_ok v u
  | op o a b ia ib =>
    simp only [jet] at H
    cases A : jet M Q a with
    | none => simp [A] at H
    | some X =>
      cases B : jet M Q b with
      | none => simp [A,B] at H
      | some Y =>
        simp only [A,B,Option.bind_some] at H
        exact op_ok o (ia A) (ib B) H
  | sq a ia =>
    simp only [jet] at H
    cases A : jet M Q a with
    | none => simp [A] at H
    | some X =>
      have Eq : sqJ X=J := Option.some.inj (by simpa only [A,Option.map_some] using H)
      exact Eq ▸ sqJ_ok (ia A)

def add (a b : E) := E.op .add a b
def sub (a b : E) := E.op .sub a b
def mul (a b : E) := E.op .mul a b
def div (a b : E) := E.op .div a b
def h (a : E) := E.op .ent a (.c 0)
def l (a : E) := E.op .log a (.c 0)
local infixl:65 " +. " => add
local infixl:65 " -. " => sub
local infixl:70 " *. " => mul
local infixl:70 " /. " => div

def c := E.c
def m := E.m
def q := E.q
def s := c 0.6112
def o := c 1
def z := c 2
def w2 := c 0.03
def w3 := c 0.97
def aE := (w2 *. h (c (1/4)) +. w3 *. h (c (1/8))) /. l z
def thetaE := (c 0.5 -. E.sq s) /. (s -. E.sq s) -. c 0.014
def rankE (r : E) :=
  h (thetaE *. r +. (o -. thetaE) *. E.sq r) -. thetaE *. h r -. (o -. thetaE) *. h (.sq r)
def bE := E.sq (m /. q)
def eE := m *. (h q /. q)
def uE := bE *. h (.sq q)
def tE := z *. m *. q /. (m +. q)
def teE := z *. q *. (o -. q)
def alphaE := (o -. m *. m) *. h (z *. m /. (o +. m)) -.
  bE *. (o -. E.sq q) *. h (z *. q /. (o +. q)) -. (o -. bE) *. h tE
def poolE (a : ℚ) :=
  bE *. h (.sq q +. c a *. teE) +. (o -. bE) *. h (c a *. tE) -. h m -.
    h (s *. s +. z *. c a *. s *. (o -. s)) +. h s
def b42 : E :=
  (c (257363/27800) +. c 9.55 *. (z *. s -. o)) *.
      (uE -. eE -. (h (s *. s) -. h s)) +.
  (o -. z *. aE) *. (h m -. eE) +.
  aE *. (h (m *. m) -. uE +. alphaE) +.
  w2 *. poolE (1/4) +. w3 *. poolE (1/8) +.
  (c 9.55 *. (z *. s -. o)) *. (rankE m -. rankE s) +. c 0.00145
def normE := b42 /. E.sq m

theorem b42_exact {m q : ℝ} (M : m∈Icc (0.6112:ℝ) 0.640)
    (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    val m q b42 = S2 m q := by
  rw [original_B42_exact_two_rate M Q MQ]
  simp only [val,b42,poolE,alphaE,tE,teE,uE,eE,bE,rankE,thetaE,aE,w2,w3,z,o,s,c,
    FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.m,add,sub,mul,div,h,l,opR,
    FranklV22ShiftLateScalar.h_eq_bin,←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  unfold pooledTwoRate α₂ live2 countOneEdge A0 FranklV22YZB18CalibratedCountEndpoints.calibration
    referenceDiff originalB originalL sourceA sourceν sourceΓ sourceT sourceS rank sourceθ
  norm_num [sourceS,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  ring

theorem normE_exact {m q : ℝ} (M : m∈Icc (0.6112:ℝ) 0.640)
    (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    val m q normE = S2 m q/m^2 := by
  change val m q b42/m^2 = _
  rw [b42_exact M Q MQ]

open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed moving_seed)
open FranklV22YZEarlyActualCenter (signed_line)

def meanJet (M Q : QInterval) := jet (liftSeeds M 1) (liftSeeds Q 0) normE
def target : ℚ := 5.90174328
def pass (M Q : QInterval) : Bool :=
  match meanJet M Q with
  | none => false
  | some J => decide (target < J.der.lo)

theorem all_mean_derivatives {M Q : QInterval} {J : Jet}
    (E : meanJet M Q = some J) {u q : ℝ} (U : Holds M u) (Q' : Holds Q q) :
    ∃ d, Holds J.der d ∧ HasDerivAt (fun t=>val t q normE) d u :=
  (jet_sound (moving_seed U) (fixed_seed Q' u) normE E).2

theorem original_closed_mean_increase {M Q : QInterval}
    (B : pass M Q=true)
    {m0 m1 q : ℝ} (U0 : Holds M m0) (U1 : Holds M m1) (V : Holds Q q)
    (A0 : m0∈Icc (0.6112:ℝ) 0.640) (A1 : m1∈Icc (0.6112:ℝ) 0.640)
    (QR : q∈Icc (0.629:ℝ) 0.800) (O : m0≤m1) (MQ : m1≤q) :
    S2 m0 q/m0^2 + 5.90174328*(m1-m0) ≤ S2 m1 q/m1^2 := by
  unfold pass at B
  cases E : meanJet M Q with
  | none => simp [E] at B
  | some J =>
    have D : target < J.der.lo := by simpa [E] using B
    obtain ⟨d,Hd,Eq⟩ := signed_line (fun t=>val t q normE) M J.der m0 m1 U0 U1
      (fun u H => all_mean_derivatives E H V)
    rw [normE_exact A0 QR (O.trans MQ),normE_exact A1 QR MQ] at Eq
    have L : (5.90174328:ℝ)<d := by
      have C : (target:ℝ)<(J.der.lo:ℝ) := (Rat.cast_lt (K:=ℝ)).mpr D
      simpa only [target,Rat.cast_ofScientific] using C.trans_le Hd.1
    have H := mul_le_mul_of_nonneg_right L.le (sub_nonneg.mpr O)
    linarith only [Eq,H]

end FranklV22YZB21K3Mean
#print axioms FranklV22YZB21K3Mean.b42_exact
#print axioms FranklV22YZB21K3Mean.jet_sound

#print axioms FranklV22YZB21K3Mean.original_closed_mean_increase
