import Suite.FranklV22YZB22K5Coefficient
namespace FranklV22YZB22K5CoefficientCentered
open Real Set
open FranklV22YZB22K5Coefficient (coefE literal_coefficient_ast test test_sound)
open FranklV22YZB22K5EntropyContact (coeff5)
open FranklV22YZB21K3Mean (val jet jet_sound)
open FranklV22YZIntervals
open FranklV22YZEarlyActualJet
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed moving_seed)
open FranklV22YZEarlyActualCenter (signed_line)

def mid (I : QInterval) : ℚ := (I.lo+I.hi)/2
def centered (I : QInterval) : Option QInterval := do
  let c := mid I
  let V ← jet (liftSeeds (point 0) 0) (liftSeeds (point c) 0) coefE
  let D ← jet (liftSeeds (point 0) 0) (liftSeeds I 1) coefE
  return add V.val (rmul D.der (sub I (point c)))

theorem centered_sound (I : QInterval) {B : QInterval} (H : centered I=some B)
    {q : ℝ} (Q : Holds I q) : Holds B (val 0 q coefE) := by
  have N : I.lo≤I.hi := by exact_mod_cast Q.1.trans Q.2
  let c := mid I
  have HQ : Holds I (c:ℝ) := by
    have J : I.lo≤c ∧ c≤I.hi := by dsimp [c,mid]; constructor <;> linarith only [N]
    exact ⟨by exact_mod_cast J.1,by exact_mod_cast J.2⟩
  have H0 : Holds (point 0) (0:ℝ) := by simpa using point_ok (0:ℚ)
  unfold centered at H
  cases E : jet (liftSeeds (point 0) 0) (liftSeeds (point (mid I)) 0) coefE with
  | none => simp [E] at H
  | some V =>
    cases F : jet (liftSeeds (point 0) 0) (liftSeeds I 1) coefE with
    | none => simp [E,F] at H
    | some D =>
      simp [E,F] at H
      subst B
      have S := (jet_sound (fixed_seed H0 (0:ℝ)) (fixed_seed (point_ok c) 0) coefE E).1
      obtain ⟨d,HD,R⟩ := signed_line (fun u=>val 0 u coefE) I D.der (c:ℝ) q HQ Q
        (fun u U=>(jet_sound (fixed_seed H0 u) (moving_seed U) coefE F).2)
      have J := rmul_ok HD (sub_ok Q (point_ok c))
      rw [show val 0 q coefE=val 0 (c:ℝ) coefE+d*(q-(c:ℝ)) by linarith only [R]]
      exact add_ok S J

def paid (I : QInterval) : Bool :=
  test I || match centered I with
  | none => false
  | some J => decide ((5.82079:ℚ)<J.lo)

theorem paid_sound {I : QInterval} (H : paid I=true) {q : ℝ}
    (Q : q∈Icc (0.700:ℝ) 0.800) (E : Holds I q) : (5.82079:ℝ)<coeff5 q := by
  rcases Bool.or_eq_true_iff.mp H with L|R
  · exact test_sound L Q E
  cases C : centered I with
  | none => simp [C] at R
  | some J =>
    have T : (5.82079:ℚ)<J.lo := by simpa [C] using R
    have Y := (centered_sound I C E).1
    rw [literal_coefficient_ast Q] at Y
    simpa only [Rat.cast_ofScientific] using ((Rat.cast_lt (K:=ℝ)).mpr T).trans_le Y

def check : ℕ→QInterval→Bool
  | 0,I => paid I
  | n+1,I => paid I || (check n ⟨I.lo,mid I⟩ && check n ⟨mid I,I.hi⟩)

theorem check_sound (n : ℕ) (I : QInterval) (H : check n I=true) {q : ℝ}
    (Q : q∈Icc (0.700:ℝ) 0.800) (E : Holds I q) : (5.82079:ℝ)<coeff5 q := by
  induction n generalizing I with
  | zero => exact paid_sound H Q E
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact paid_sound L Q E
    obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp R
    by_cases C : q≤(mid I:ℝ)
    · exact ih ⟨I.lo,mid I⟩ L ⟨E.1,C⟩
    · exact ih ⟨mid I,I.hi⟩ R ⟨(lt_of_not_ge C).le,E.2⟩

end FranklV22YZB22K5CoefficientCentered
#print axioms FranklV22YZB22K5CoefficientCentered.check_sound
