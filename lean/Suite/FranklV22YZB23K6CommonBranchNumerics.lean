import Suite.FranklV22YZB22K4ContactProgram
import Suite.FranklV22YZEarlyDirectedFull
import Suite.FranklV22YZB23K6CommonBranch
namespace FranklV22YZB23K6CommonBranchNumerics
open Set Real
open FranklV22YZB23K6CommonBranch
open FranklV22YZB20ActualCommon (original_common_k_range)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateS30RawAccount (originalK)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB22K4ContactProgram (enclose enclose_sound)
open FranklV22YZB21K3Mean (E val add sub mul div c q m h)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZEarlyDirectedFull (left right box_cases)
local infixl:65 " +." => add
local infixl:65 " -." => sub
local infixl:70 " *." => mul
local infixl:70 " /." => div
set_option maxHeartbeats 2000000
def x2 := E.sq (q +. m)
def q2 := E.sq q
def K (p : E) := h p /. p -. c 0.7
def arm := K x2
def cutoff := x2 *. arm -. c (0.6112^2) *. K q2
def hinge := c (0.6112^2) *. K q2 -. c (0.18^2) *. arm

theorem lit {u q : ℝ} :
    val u q arm=A0 ((q+u)^2)-0.7 ∧
    val u q cutoff=(q+u)^2*(A0 ((q+u)^2)-0.7)-sourceS^2*(A0 (q^2)-0.7) ∧
    val u q hinge=sourceS^2*(A0 (q^2)-0.7)-(0.18:ℝ)^2*(A0 ((q+u)^2)-0.7) := by
  norm_num [arm,cutoff,hinge,K,x2,q2,A0,sourceS,val,add,sub,mul,div,c,
    FranklV22YZB21K3Mean.q,FranklV22YZB21K3Mean.m,h,opR,
    FranklV22ShiftLateScalar.h_eq_bin,←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin,
    Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]

def pos (f : E) (X Q : QInterval) : Bool :=
  match enclose f X Q with
  | none => false
  | some J => decide (0<J.lo)
theorem pos_sound {f : E} {X Q : QInterval} {q x : ℝ} (OX : Holds X x) (OQ : Holds Q q)
    (OK : pos f X Q=true) : 0<val x q f := by
  unfold pos at OK
  cases T : enclose f X Q with
  | none => simp [T] at OK
  | some J =>
    rw [T,decide_eq_true_eq] at OK
    exact (Rat.cast_pos.mpr OK).trans_le (enclose_sound T OX OQ).1

def pass (X Q : QInterval) : Bool := pos arm X Q && pos cutoff X Q && pos hinge X Q
def cover : ℕ→QInterval→QInterval→Bool
  | 0,X,Q => pass X Q
  | n+1,X,Q => pass X Q ||
    (cover n (left X) (left Q) && cover n (left X) (right Q) &&
     cover n (right X) (left Q) && cover n (right X) (right Q))

theorem cover_sound (n : ℕ) {X Q : QInterval} {q x : ℝ}
    (OX : Holds X x) (OQ : Holds Q q) (OK : cover n X Q=true) :
    0<val x q arm ∧ 0<val x q cutoff ∧ 0<val x q hinge := by
  induction n generalizing X Q with
  | zero =>
    obtain ⟨⟨A,B⟩,C⟩ := by simpa only [cover,pass,Bool.and_eq_true] using OK
    exact ⟨pos_sound OX OQ A,pos_sound OX OQ B,pos_sound OX OQ C⟩
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp OK with H|H
    · obtain ⟨⟨A,B⟩,C⟩ := by simpa only [pass,Bool.and_eq_true] using H
      exact ⟨pos_sound OX OQ A,pos_sound OX OQ B,pos_sound OX OQ C⟩
    obtain ⟨⟨⟨A,B⟩,C⟩,D⟩ := by simpa only [Bool.and_eq_true] using H
    rcases box_cases OX with L|R <;> rcases box_cases OQ with U|W
    · exact ih L U A
    · exact ih L W B
    · exact ih R U C
    · exact ih R W D

def Xb : QInterval := ⟨-0.012,0.012⟩
def Qb : QInterval := ⟨0.629,0.700⟩
theorem cert : cover 8 Xb Qb=true := by native_decide

theorem actual_K6_first_common_branch {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : |x-q|≤0.012) : common q x=root q x ∧ 0<g x := by
  obtain ⟨L,U⟩ := abs_le.mp X
  have HX : Holds Xb (x-q) := ⟨by simpa [Xb,Rat.cast_ofScientific] using L,by exact_mod_cast U⟩
  have HQ : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  obtain ⟨A,B,C⟩ := cover_sound 8 HX HQ cert
  obtain ⟨EA,EB,EC⟩ := lit (u:=x-q) (q:=q)
  have EQ : q+(x-q)=x := by ring
  rw [EQ] at EA EB EC
  rw [EA] at A
  rw [EB] at B
  rw [EC] at C
  have X' : x∈Icc (0.617:ℝ) 0.712 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have K := original_common_k_range.2
  have G : 0<g x := by unfold g; linarith only [A,K]
  refine ⟨first_branch Q X' G ?_ ?_,G⟩
  · have T : 0≤(x^2-sourceS^2)*(0.7-originalK) := by
      apply mul_nonneg _ (sub_nonneg.mpr K.le)
      have XR : sourceS≤x := by norm_num [sourceS]; linarith [X'.1]
      exact sub_nonneg.mpr ((sq_le_sq₀ (by norm_num [sourceS]) (by linarith [X'.1])).mpr XR)
    unfold g
    nlinarith only [T,B]
  · have T : 0≤(sourceS^2-(0.18:ℝ)^2)*(0.7-originalK) := by
      apply mul_nonneg (by norm_num [sourceS]) (sub_nonneg.mpr K.le)
    unfold g
    nlinarith only [T,C]
end FranklV22YZB23K6CommonBranchNumerics
#print axioms FranklV22YZB23K6CommonBranchNumerics.actual_K6_first_common_branch

