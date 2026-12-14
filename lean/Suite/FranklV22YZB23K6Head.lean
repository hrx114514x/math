import Suite.FranklV22YZB23K6ActualU2
import Suite.FranklV22YZFastJet
namespace FranklV22YZB23K6Head
open Set Real
open Finset (range sum_range_succ)
open FranklV22YZB23K6Moment (b component2 headV2 a2)
open FranklV22YZB23K6Reciprocal (a1)
open FranklV22YZB23K6ActualU2 (A2 N M0 val_A2 val_N val_M literal_G1_wide)
open FranklV22YZB22K4Endpoint (G1E p0)
open FranklV22YZB22Support (coeff4)
open FranklV22YZB18LiteralIdentity (M)
open FranklV22YZIntervals
open FranklV22YZEarlyActualJet (rmul rmul_ok sqI sqI_ok)
open FranklV22YZB21K3Mean (E val c q m z)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZEarlyDirectedFull (left right box_cases)
local infixl:65 " +. " => FranklV22YZB21K3Mean.add
local infixl:65 " -. " => FranklV22YZB21K3Mean.sub
local infixl:70 " *. " => FranklV22YZB21K3Mean.mul
local infixl:70 " /. " => FranklV22YZB21K3Mean.div
set_option maxHeartbeats 2100000

def C0 : E := c 0.25 +. c 6.5 *. (q -. c 0.629)
def B1 : E := M0 /. z -. G1E -. z *. C0 *. p0
def B2 : E := M0 /. c 6 +. C0
def T : E := (c 0 -. A2 m) /. N q

theorem val_C0 (x q : ℝ) : val x q C0=coeff4 q := by
  unfold C0 coeff4
  norm_num [FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.mul,
    FranklV22YZB21K3Mean.q,c,val,opR,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
theorem val_B1 {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) : val x q B1=b q 0 := by
  rw [FranklV22YZB23K6Moment.b_zero]
  simp [B1,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.div,FranklV22YZB21K3Mean.mul,
    z,c,p0,FranklV22YZB21K3Mean.q,val,opR,val_C0,val_M,literal_G1_wide Q]
theorem val_B2 (x q : ℝ) : val x q B2=b q 1 := by
  simp [B2,FranklV22YZB21K3Mean.add,FranklV22YZB21K3Mean.div,c,val,opR,val_C0,val_M,b]
  ring
theorem val_T (x q : ℝ) : val x q T=a2 x/a1 q := by
  simp [T,val,FranklV22YZB21K3Mean.sub,FranklV22YZB21K3Mean.div,c,
    FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,opR,val_N,val_A2]

def pI (P : QInterval) : ℕ → QInterval
  | 0 => point 1
  | n+1 => rmul (pI P n) P

theorem pI_sound {P : QInterval} {x : ℝ} (H : Holds P x) (n : ℕ) : Holds (pI P n) (x^n) := by
  induction n with
  | zero => simpa [pI] using point_ok (1:ℚ)
  | succ n ih => simpa [pI,pow_succ] using rmul_ok ih H

def bI (BM U V : QInterval) : ℕ → QInterval
  | 0 => U
  | 1 => V
  | n+2 => rmul BM (point (1/(((n:ℚ)+3)*((n:ℚ)+4))))
theorem bI_sound {BM U V : QInterval} {q : ℝ} (HM : Holds BM M)
    (HU : Holds U (b q 0)) (HV : Holds V (b q 1)) (n : ℕ) : Holds (bI BM U V n) (b q n) := by
  rcases n with _ | (_ | n)
  · exact HU
  · exact HV
  · have H0 : n+2≠0 := by omega
    have H1 : n+2≠1 := by omega
    have HB : b q (n+1+1)=M*(1/(((n:ℝ)+3)*((n:ℝ)+4))) := by
      have A : n+1+1≠0 := by omega
      have B : n+1+1≠1 := by omega
      simp only [b,A,B,if_false,sub_zero,add_zero,Nat.cast_add,Nat.cast_one]
      rw [show (n:ℝ)+1+1+1=(n:ℝ)+3 by ring,show (n:ℝ)+1+1+2=(n:ℝ)+4 by ring]
      ring
    rw [HB]
    simpa [bI] using
      (rmul_ok HM (point_ok (1/(((n:ℚ)+3)*((n:ℚ)+4)))))

def dI (X Q TI : QInterval) (n : ℕ) : QInterval :=
  sub
    (rmul (point (((n:ℚ)+1)*(n:ℚ))) (pI X (n-1)))
    (rmul (rmul (point ((n:ℚ)+1)) (pI Q n)) TI)
theorem dI_sound {X Q TI : QInterval} {q x : ℝ}
    (HX : Holds X x) (HQ : Holds Q q) (HT : Holds TI (a2 x/a1 q)) (n : ℕ) :
    Holds (dI X Q TI n) (component2 (n+1) q x) := by
  have H := sub_ok
    (rmul_ok (point_ok (((n:ℚ)+1)*(n:ℚ))) (pI_sound HX (n-1)))
    (rmul_ok (rmul_ok (point_ok ((n:ℚ)+1)) (pI_sound HQ n)) HT)
  simpa [dI,component2,Nat.cast_add] using H

def headI (X Q TI BM U V : QInterval) : ℕ → QInterval
  | 0 => point 0
  | n+1 => add (headI X Q TI BM U V n) (rmul (bI BM U V n) (sqI (dI X Q TI n)))
theorem headI_sound {X Q TI BM U V : QInterval} {q x : ℝ}
    (HX : Holds X x) (HQ : Holds Q q) (HT : Holds TI (a2 x/a1 q))
    (HM : Holds BM M) (HU : Holds U (b q 0)) (HV : Holds V (b q 1)) (n : ℕ) :
    Holds (headI X Q TI BM U V n) (∑ j ∈ range n, b q j*(component2 (j+1) q x)^2) := by
  induction n with
  | zero => simpa [headI] using point_ok (0:ℚ)
  | succ n ih =>
    rw [sum_range_succ]
    exact add_ok ih (rmul_ok (bI_sound HM HU HV n) (sqI_ok (dI_sound HX HQ HT n)))

def box (X Q : QInterval) : Option QInterval := do
  let R ← fastCentered T X Q
  let B ← fastCentered M0 (point 0) (point 0)
  let L ← fastCentered B1 (point 0) Q
  let U ← fastCentered B2 (point 0) Q
  return headI X Q R B L U 23
theorem box_sound {X Q J : QInterval} {q x : ℝ} (E : box X Q=some J)
    (HX : Holds X x) (HQ : Holds Q q) (QR : q∈Icc (0.629:ℝ) 0.800) : Holds J (headV2 q x) := by
  unfold box at E
  cases R : fastCentered T X Q with
  | none => simp [R] at E
  | some r =>
    cases B : fastCentered M0 (point 0) (point 0) with
    | none => simp [R,B] at E
    | some b =>
      cases L : fastCentered B1 (point 0) Q with
      | none => simp [R,B,L] at E
      | some l =>
        cases U : fastCentered B2 (point 0) Q with
        | none => simp [R,B,L,U] at E
        | some u =>
          simp [R,B,L,U] at E
          subst J
          have A := fastCentered_sound T X Q R HX HQ
          have C := fastCentered_sound M0 (point 0) (point 0) B (point_ok 0) (point_ok 0)
          have D := fastCentered_sound B1 (point 0) Q L (point_ok 0) HQ
          have F := fastCentered_sound B2 (point 0) Q U (point_ok 0) HQ
          rw [val_T] at A
          rw [val_M] at C
          rw [val_B1 QR] at D
          rw [val_B2] at F
          exact headI_sound HX HQ A C D F 23

def pass (X Q : QInterval) : Bool :=
  match box X Q with
  | none => false
  | some J => decide (J.hi<(110:ℚ))
theorem pass_sound {X Q : QInterval} {q x : ℝ}
    (HX : Holds X x) (HQ : Holds Q q) (QR : q∈Icc (0.629:ℝ) 0.800)
    (H : pass X Q=true) : headV2 q x < 110 := by
  unfold pass at H
  cases E : box X Q with
  | none => simp [E] at H
  | some J =>
    rw [E,decide_eq_true_eq] at H
    exact (box_sound E HX HQ QR).2.trans_lt (by exact_mod_cast H)

def cover : ℕ → QInterval → QInterval → Bool
  | 0,X,Q => pass X Q
  | n+1,X,Q => pass X Q ||
    if X.hi-X.lo≤Q.hi-Q.lo then cover n X (left Q) && cover n X (right Q)
    else cover n (left X) Q && cover n (right X) Q

theorem cover_sound (n : ℕ) {X Q : QInterval} {x q : ℝ}
    (HX : Holds X x) (HQ : Holds Q q) (QR : q∈Icc (0.629:ℝ) 0.800)
    (H : cover n X Q=true) : headV2 q x < 110 := by
  induction n generalizing X Q with
  | zero => exact pass_sound HX HQ QR H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with A|A
    · exact pass_sound HX HQ QR A
    by_cases B : X.hi-X.lo≤Q.hi-Q.lo
    · rw [if_pos B] at A
      obtain ⟨C,D⟩ := Bool.and_eq_true_iff.mp A
      rcases box_cases HQ with E|F
      · exact ih HX E C
      · exact ih HX F D
    · rw [if_neg B] at A
      obtain ⟨C,D⟩ := Bool.and_eq_true_iff.mp A
      rcases box_cases HX with E|F
      · exact ih E HQ C
      · exact ih F HQ D
end FranklV22YZB23K6Head
#print axioms FranklV22YZB23K6Head.cover_sound

