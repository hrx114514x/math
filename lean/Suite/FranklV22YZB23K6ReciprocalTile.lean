import Suite.FranklV22YZB22K4ContactProgram
import Suite.FranklV22YZEarlyDirectedFull
import Suite.FranklV22YZB23K6Reciprocal
namespace FranklV22YZB23K6ReciprocalTile
open Real Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB23K6Reciprocal (R2)
open FranklV22YZB22K4ContactProgram (enclose enclose_sound)
open FranklV22YZB21K3Mean (E val add sub mul div c q m o l)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZEarlyDirectedFull (left right box_cases)
local infixl:65 " -." => sub
local infixl:70 " *." => mul
local infixl:70 " /." => div

def e : E := o /. ((o -. m) *. (c 0 -. l (o -. q)) *. E.sq m) -.
  c 2 *. ((c 0 -. l (o -. m)) /. (c 0 -. l (o -. q)) -. o) /. (E.sq m *. m)

theorem literal (q x : ℝ) : val x q e=R2 q x := by
  simp only [e,sub,mul,div,FranklV22YZB21K3Mean.o,FranklV22YZB21K3Mean.c,
    FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.m,l,val,opR]
  unfold R2
  simp [pow_succ _ 2,div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

def pass (X Q : QInterval) : Bool :=
  match enclose e X Q with
  | none => false
  | some J => decide ((5:ℚ)<J.lo)

theorem pass_sound {X Q : QInterval} {q x : ℝ} (OX : Holds X x) (OQ : Holds Q q)
    (OK : pass X Q=true) : (5:ℝ)<R2 q x := by
  unfold pass at OK
  cases T : enclose e X Q with
  | none => simp [T] at OK
  | some J =>
    rw [T,decide_eq_true_eq] at OK
    have H := (enclose_sound T OX OQ).1
    rw [literal] at H
    exact (by exact_mod_cast OK : (5:ℝ)<(J.lo:ℝ)).trans_le H

def cover : ℕ→QInterval→QInterval→Bool
  | 0,X,Q => pass X Q
  | n+1,X,Q => pass X Q ||
    (cover n (left X) (left Q) && cover n (left X) (right Q) &&
     cover n (right X) (left Q) && cover n (right X) (right Q))

theorem cover_sound (n : ℕ) {X Q : QInterval} {q x : ℝ}
    (OX : Holds X x) (OQ : Holds Q q) (OK : cover n X Q=true) : (5:ℝ)<R2 q x := by
  induction n generalizing X Q with
  | zero => exact pass_sound OX OQ OK
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp OK with H|H
    · exact pass_sound OX OQ H
    obtain ⟨⟨⟨A,B⟩,C⟩,D⟩ := by simpa only [Bool.and_eq_true] using H
    rcases box_cases OX with L|R <;> rcases box_cases OQ with U|W
    · exact ih L U A
    · exact ih L W B
    · exact ih R U C
    · exact ih R W D
end FranklV22YZB23K6ReciprocalTile
