import Suite.FranklV22YZB21K3CompactProgram
namespace FranklV22YZB21K3PaidTiles
open Set
open FranklV22YZIntervals
open FranklV22YZB21K3Compact
open FranklV22YZB21K3CompactProgram (paidBox actual_paid_slope_range)
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)

def mid (I : QInterval) := (I.lo+I.hi)/2
def loHalf (I : QInterval) : QInterval := ⟨I.lo,mid I⟩
def hiHalf (I : QInterval) : QInterval := ⟨mid I,I.hi⟩
def chooseQ (M Q : QInterval) : Bool := decide (4*(M.hi-M.lo) ≤ Q.hi-Q.lo)
def paid (M Q : QInterval) : Bool :=
  match paidBox M Q with
  | none => false
  | some J => decide (0<J.lo)
def check : ℕ→QInterval→QInterval→Bool
  | 0,M,Q => decide (Q.hi<M.lo) || paid M Q
  | n+1,M,Q => decide (Q.hi<M.lo) || (paid M Q ||
    if chooseQ M Q then check n M (loHalf Q) && check n M (hiHalf Q)
    else check n (loHalf M) Q && check n (hiHalf M) Q)

theorem paid_sound {M Q : QInterval} (H : paid M Q=true)
    {m q : ℝ} (HM : Holds M m) (HQ : Holds Q q)
    (MR : m∈Icc (0.6112:ℝ) 0.640) (QR : q∈Icc (0.629:ℝ) 0.800) :
    0<paidNumerator m q := by
  unfold paid at H
  cases E : paidBox M Q with
  | none => simp [E] at H
  | some J =>
    have L : 0<J.lo := by simpa [E] using H
    exact (Rat.cast_pos.mpr L).trans_le (actual_paid_slope_range E HM HQ MR QR).1

theorem box_prune_impossible {M Q : QInterval} {m q : ℝ}
    (HM : Holds M m) (HQ : Holds Q q) (MQ : m≤q) (P : Q.hi<M.lo) : False :=
  (not_lt_of_ge <| HM.1.trans (MQ.trans HQ.2)) ((Rat.cast_lt (K:=ℝ)).mpr P)

theorem check_sound (n : ℕ) (M Q : QInterval) (H : check n M Q=true)
    {m q : ℝ} (HM : Holds M m) (HQ : Holds Q q)
    (MR : m∈Icc (0.6112:ℝ) 0.640) (QR : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    0<paidNumerator m q := by
  induction n generalizing M Q with
  | zero =>
    rcases Bool.or_eq_true_iff.mp H with P|B
    · exact (box_prune_impossible HM HQ MQ (by simpa using P)).elim
    · exact paid_sound B HM HQ MR QR
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with P|B
    · exact (box_prune_impossible HM HQ MQ (by simpa using P)).elim
    rcases Bool.or_eq_true_iff.mp B with P|B
    · exact paid_sound P HM HQ MR QR
    by_cases E : chooseQ M Q=true
    · rw [if_pos E] at B
      obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp B
      by_cases X : q≤(mid Q:ℝ)
      · exact ih M (loHalf Q) L HM ⟨HQ.1,X⟩
      · exact ih M (hiHalf Q) R HM ⟨(lt_of_not_ge X).le,HQ.2⟩
    · rw [if_neg E] at B
      obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp B
      by_cases X : m≤(mid M:ℝ)
      · exact ih (loHalf M) Q L ⟨HM.1,X⟩ HQ
      · exact ih (hiHalf M) Q R ⟨(lt_of_not_ge X).le,HM.2⟩ HQ

def originalM : QInterval := ⟨0.6112,0.640⟩
def originalQ : QInterval := ⟨0.629,0.800⟩

theorem full_original_K3_of_paid_check (n : ℕ) (B : check n originalM originalQ=true)
    {m q : ℝ} (MR : m∈Icc (0.6112:ℝ) 0.640) (QR : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    S2 sourceS q/sourceS^2+5.90174328*(m-sourceS)≤S2 m q/m^2 := by
  apply original_K3_from_actual_paid_slice MR QR MQ
  intro u U
  have UR : u∈Icc (0.6112:ℝ) 0.640 := ⟨by linarith [U.1,show sourceS=(0.6112:ℝ) by norm_num [sourceS]],U.2.le.trans MR.2⟩
  have HU : Holds originalM u := by
    constructor
    · exact_mod_cast UR.1
    · exact_mod_cast UR.2
  have HQ : Holds originalQ q := by
    constructor
    · exact_mod_cast QR.1
    · exact_mod_cast QR.2
  exact check_sound n _ _ B HU HQ UR QR (U.2.le.trans MQ)

end FranklV22YZB21K3PaidTiles
#print axioms FranklV22YZB21K3PaidTiles.full_original_K3_of_paid_check
