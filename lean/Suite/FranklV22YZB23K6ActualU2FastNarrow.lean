import Suite.FranklV22YZB23K6ActualU2
import Suite.FranklV22YZFastJet
import Suite.FranklV22YZLateActualRateBranchJet
namespace FranklV22YZB23K6ActualU2
open Set
open FranklV22YZIntervals (QInterval Holds add mul add_ok mul_ok)
open FranklV22YZLateActualRateBranchJet (sqrtI sqrtI_sound)
open FranklV22YZB23K6CommonBranch (g)
open FranklV22YZB23K6CommonBranchNumerics (actual_K6_first_common_branch)
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZB21K3Mean (E val)
open FranklV22YZB23K6CommonCurvature (U2 U actual_U_second)
open FranklV22YZEarlyDirectedFull (left right box_cases)
def box (X Q : QInterval) : Option QInterval := do
  let B ← fastCentered baseE X Q
  let A ← fastCentered ratioE X Q
  let C ← fastCentered rootPayE X Q
  let D ← sqrtI A
  return add B (mul D C)

theorem box_sound {X Q J : QInterval} {x q : ℝ} (H : box X Q=some J)
    (XH : Holds X x) (QH : Holds Q q) (QR : q∈Icc (0.629:ℝ) 0.700)
    (XR : |x|≤0.012) : Holds J (U2 q (q+x)) := by
  unfold box at H
  cases B : fastCentered baseE X Q with
  | none => simp [B] at H
  | some b =>
    cases A : fastCentered ratioE X Q with
    | none => simp [B,A] at H
    | some a =>
      cases C : fastCentered rootPayE X Q with
      | none => simp [B,A,C] at H
      | some c =>
        cases D : sqrtI a with
        | none => simp [B,A,C,D] at H
        | some d =>
          simp [B,A,C,D] at H
          subst J
          have V := add_ok (fastCentered_sound baseE X Q B XH QH)
            (mul_ok (sqrtI_sound (fastCentered_sound ratioE X Q A XH QH) D) (fastCentered_sound rootPayE X Q C XH QH))
          have GQ := (actual_K6_first_common_branch (x:=q) QR (by norm_num)).2
          have GX := (actual_K6_first_common_branch (x:=q+x) QR (by simpa using XR)).2
          rwa [val_U2 ⟨QR.1,by linarith [QR.2]⟩ GQ GX] at V

def pass (X Q : QInterval) : Bool :=
  match box X Q with
  | none => false
  | some J => decide ((5:ℚ)<J.lo)
def cover : ℕ→QInterval→QInterval→Bool
  | 0,X,Q => pass X Q
  | n+1,X,Q => pass X Q ||
    if X.hi-X.lo ≤ Q.hi-Q.lo then cover n X (left Q) && cover n X (right Q)
    else cover n (left X) Q && cover n (right X) Q

theorem cover_sound (n : ℕ) {X Q : QInterval} {q x : ℝ}
    (OX : Holds X x) (OQ : Holds Q q) (L : q∈Icc (0.629:ℝ) 0.700) (R : |x|≤0.012)
    (OK : cover n X Q=true) : (5:ℝ)<U2 q (q+x) := by
  have PS {X Q : QInterval} (OX : Holds X x) (OQ : Holds Q q)
      (B : pass X Q=true) : (5:ℝ)<U2 q (q+x) := by
    unfold pass at B
    cases T : box X Q with
    | none => simp [T] at B
    | some J =>
      rw [T,decide_eq_true_eq] at B
      have V := (box_sound T OX OQ L R).1
      exact (by exact_mod_cast B : (5:ℝ)<(J.lo:ℝ)).trans_le V
  induction n generalizing X Q with
  | zero => exact PS OX OQ OK
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp OK with H|H
    · exact PS OX OQ H
    by_cases K : X.hi-X.lo ≤ Q.hi-Q.lo
    · rw [if_pos K] at H
      obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp H
      rcases box_cases OQ with J|J
      · exact ih OX J A
      · exact ih OX J B
    · rw [if_neg K] at H
      obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp H
      rcases box_cases OX with J|J
      · exact ih J OQ A
      · exact ih J OQ B

def Xb : QInterval := ⟨-0.0001,0.0001⟩
def Qb : QInterval := ⟨0.6499,0.6501⟩
theorem cert : cover 0 Xb Qb=true := by native_decide

theorem actual_narrow_U2_gt_five {q x : ℝ} (Q : q∈Icc (0.6499:ℝ) 0.6501)
    (X : |x-q|≤0.0001) : (5:ℝ)<U2 q x := by
  obtain ⟨L,U⟩ := abs_le.mp X
  have HX : Holds Xb (x-q) := ⟨by simpa [Xb,Rat.cast_ofScientific] using L,by exact_mod_cast U⟩
  have HQ : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  have QR : q∈Icc (0.629:ℝ) 0.700 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have XR : |x-q|≤0.012 := by linarith
  have A := cover_sound 0 HX HQ QR XR cert
  rwa [show q+(x-q)=x by ring] at A

theorem actual_narrow_U_curvature_gt_five {q x : ℝ} (Q : q∈Icc (0.6499:ℝ) 0.6501)
    (X : |x-q|≤0.0001) : (5:ℝ)<deriv (deriv (U q)) x := by
  have QR : q∈Icc (0.629:ℝ) 0.700 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  rw [(actual_U_second QR (show |x-q|<0.012 by linarith)).deriv]
  exact actual_narrow_U2_gt_five Q X
end FranklV22YZB23K6ActualU2
#print axioms FranklV22YZB23K6ActualU2.actual_narrow_U_curvature_gt_five

