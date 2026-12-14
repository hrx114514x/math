import Suite.FranklV22YZB22K5LowerTrial

namespace FranklV22YZB22K5ZeroCollar
open Real Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB22K5LowerTrial
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB21K3Mean (val jet jet_sound)
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZEarlyActualJet (Jet)
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed moving_seed)

def trialJet (P Q : QInterval) : Option Jet := jet (liftSeeds P 1) (liftSeeds Q 0) FE
def pass (P Q : QInterval) : Bool :=
  match trialJet P Q with
  | none => false
  | some J => decide (0<J.der.lo)
def mid (X : QInterval) := (X.lo+X.hi)/2
def low (X : QInterval) : QInterval := ⟨X.lo,mid X⟩
def high (X : QInterval) : QInterval := ⟨mid X,X.hi⟩
def splitP (P Q : QInterval) := decide (Q.hi-Q.lo≤P.hi-P.lo)
def check : ℕ→QInterval→QInterval→Bool
  | 0,P,Q => pass P Q
  | n+1,P,Q => pass P Q || (if splitP P Q
      then check n (low P) Q && check n (high P) Q
      else check n P (low Q) && check n P (high Q))

theorem pass_sound {P Q : QInterval} (H : pass P Q=true)
    {p q : ℝ} (HP : Holds P p) (HQ : Holds Q q) :
    ∃ d : ℝ, 0<d ∧ HasDerivAt (fun u=>val u q FE) d p := by
  unfold pass at H
  cases E : trialJet P Q with
  | none => simp [E] at H
  | some J =>
    have H' : 0<J.der.lo := by simpa [E] using H
    obtain ⟨d,D,F⟩ := (jet_sound (moving_seed HP) (fixed_seed HQ p) FE E).2
    exact ⟨d,(Rat.cast_pos.mpr H').trans_le D.1,F⟩

theorem check_sound (n : ℕ) (P Q : QInterval) (H : check n P Q=true)
    {p q : ℝ} (HP : Holds P p) (HQ : Holds Q q) :
    ∃ d : ℝ, 0<d ∧ HasDerivAt (fun u=>val u q FE) d p := by
  induction n generalizing P Q with
  | zero => exact pass_sound H HP HQ
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with C|C
    · exact pass_sound C HP HQ
    by_cases E : splitP P Q=true
    · rw [if_pos E] at C
      obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp C
      by_cases X : p≤(mid P:ℝ)
      · exact ih (low P) Q L ⟨HP.1,X⟩ HQ
      · exact ih (high P) Q R ⟨(lt_of_not_ge X).le,HP.2⟩ HQ
    · rw [if_neg E] at C
      obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp C
      by_cases X : q≤(mid Q:ℝ)
      · exact ih P (low Q) L HP ⟨HQ.1,X⟩
      · exact ih P (high Q) R HP ⟨(lt_of_not_ge X).le,HQ.2⟩

/-- The directed box may contain p=0. The literal source secant is only used
at positive p; the rescaled score extends differentiably to zero and vanishes
there by the true calibrated count contact. -/
theorem genuine_zero_collar (n : ℕ) {P Q : QInterval} (OK : check n P Q=true)
    {p q : ℝ} (Zero : Holds P 0) (HP : Holds P p) (HQ : Holds Q q)
    (PR : p∈Ioo (0:ℝ) 1) (QR : q∈Icc (0.700:ℝ) 0.800) :
    GH5 q p<G sourceS q p := by
  let f := fun u=>val u q FE
  have D (u : ℝ) (U : u∈Icc 0 p) :=
    check_sound n P Q OK (p:=u) ⟨Zero.1.trans U.1,U.2.trans HP.2⟩ HQ
  obtain ⟨u,U,E⟩ := exists_deriv_eq_slope f PR.1
    (fun u U=>(D u U).choose_spec.2.continuousAt.continuousWithinAt)
    (fun u U=>(D u ⟨U.1.le,U.2.le⟩).choose_spec.2.differentiableAt.differentiableWithinAt)
  obtain ⟨d,DP,DE⟩ := D u ⟨U.1.le,U.2.le⟩
  change HasDerivAt f d u at DE
  rw [DE.deriv] at E
  have J := (eq_div_iff (sub_pos.mpr PR.1).ne').mp E
  change d*(p-0)=val p q FE-val 0 q FE at J
  rw [literal_trial_margin QR PR.2,literal_trial_margin QR (by norm_num : (0:ℝ)<1),
    true_zero_cancellation QR,sub_zero,sub_zero] at J
  exact original_K5_lower_trial_positive QR PR (J ▸ mul_pos DP PR.1)

end FranklV22YZB22K5ZeroCollar
#print axioms FranklV22YZB22K5ZeroCollar.check_sound
#print axioms FranklV22YZB22K5ZeroCollar.genuine_zero_collar
