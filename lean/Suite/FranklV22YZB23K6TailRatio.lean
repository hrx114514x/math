import Suite.FranklV22YZB23K6ActualU2
import Suite.FranklV22YZFastJet
namespace FranklV22YZB23K6TailRatio
open Real Set
open FranklV22YZB23K6Moment (a2)
open FranklV22YZB23K6Reciprocal (a1)
open FranklV22YZB23K6ActualU2 (N A2 val_N val_A2)
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB21K3Mean (E val c m q sub div)
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZEarlyActualJetProgram (opR)
def ratio : E := div (sub (c 0) (A2 m)) (N q)
theorem ratio_real (x q : ℝ) : val x q ratio=a2 x/a1 q := by
  simp [ratio,val,sub,div,c,FranklV22YZB21K3Mean.m,FranklV22YZB21K3Mean.q,opR,val_N,val_A2]

def pass (X Q : QInterval) : Bool :=
  match fastCentered ratio X Q with
  | none => false
  | some J => decide (-2≤J.lo ∧ J.hi≤2)
theorem pass_sound {X Q : QInterval} {x q : ℝ} (HX : Holds X x) (HQ : Holds Q q)
    (H : pass X Q=true) : |a2 x/a1 q|≤2 := by
  unfold pass at H
  cases R : fastCentered ratio X Q with
  | none => simp [R] at H
  | some J =>
    rw [R,decide_eq_true_eq] at H
    have V := fastCentered_sound ratio X Q R HX HQ
    rw [ratio_real] at V
    exact abs_le.mpr ⟨(by exact_mod_cast H.1 : -(2:ℝ)≤(J.lo:ℝ)).trans V.1,
      V.2.trans (by exact_mod_cast H.2 : (J.hi:ℝ)≤2)⟩

def check : ℕ→QInterval→QInterval→Bool
  | 0,X,Q => pass X Q
  | n+1,X,Q => pass X Q ||
    (check n (left X) (left Q) && check n (left X) (right Q) &&
     check n (right X) (left Q) && check n (right X) (right Q))
theorem check_sound (n : ℕ) {X Q : QInterval} {q x : ℝ}
    (OX : Holds X x) (OQ : Holds Q q) (OK : check n X Q=true) : |a2 x/a1 q|≤2 := by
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

def Xb : QInterval := ⟨0.617,0.712⟩
def Qb : QInterval := ⟨0.629,0.700⟩
theorem cert : check 4 Xb Qb=true := by native_decide

theorem actual_K6_tail_ratio {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : |x-q|≤0.012) : |a2 x/a1 q|≤2 := by
  obtain ⟨L,U⟩ := abs_le.mp X
  have X' : x∈Icc (0.617:ℝ) 0.712 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have J : Holds Xb x := ⟨by exact_mod_cast X'.1,by exact_mod_cast X'.2⟩
  have K : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  exact check_sound 4 J K cert
end FranklV22YZB23K6TailRatio
#print axioms FranklV22YZB23K6TailRatio.actual_K6_tail_ratio

