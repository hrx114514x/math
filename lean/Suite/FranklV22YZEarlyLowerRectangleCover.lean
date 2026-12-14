import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZEarlyLowerRectangleCover
open FranklV22YZIntervals
open FranklV22YZEarlyDirectedFull (mid left right box_cases)

def trim (q m : QInterval) : QInterval := ⟨m.lo,min m.hi q.hi⟩

theorem trim_ok {Q M : QInterval} {q m : ℝ} (HQ : Holds Q q) (HM : Holds M m)
    (hmq : m≤q) : Holds (trim Q M) m := by
  unfold Holds trim
  push_cast
  exact ⟨HM.1,le_min HM.2 (hmq.trans HQ.2)⟩

def explore (pass : QInterval→QInterval→Bool) :
    ℕ→QInterval→QInterval→Bool
  | 0, q, m =>
     let mm := trim q m
     if mm.hi<mm.lo then true else pass q mm
  | n+1, q, m =>
     let mm := trim q m
     if mm.hi<mm.lo then true else if pass q mm then true else
       if mm.hi-mm.lo≤q.hi-q.lo then
          explore pass n (left q) mm && explore pass n (right q) mm
       else explore pass n q (left mm) && explore pass n q (right mm)

theorem explore_sound (pass : QInterval→QInterval→Bool) (P : ℝ→ℝ→Prop)
    (cert : ∀ {Q M q m}, Holds Q q → Holds M m → m≤q → pass Q M=true → P q m)
    (n : ℕ) {Q M : QInterval} {q m : ℝ}
    (HQ : Holds Q q) (HM : Holds M m) (hmq : m≤q)
    (H : explore pass n Q M=true) : P q m := by
  induction n generalizing Q M with
  | zero =>
    have K := trim_ok HQ HM hmq
    have NE : ¬(trim Q M).hi<(trim Q M).lo :=
       fun h => not_lt_of_ge (K.1.trans K.2) (Rat.cast_lt.mpr h)
    exact cert HQ K hmq (by simpa [explore,NE] using H)
  | succ n ih =>
    have K := trim_ok HQ HM hmq
    have NE : ¬(trim Q M).hi<(trim Q M).lo :=
       fun h => not_lt_of_ge (K.1.trans K.2) (Rat.cast_lt.mpr h)
    simp only [explore,if_neg NE] at H
    split at H
    next c => exact cert HQ K hmq c
    next _ =>
      split at H
      · have J := Bool.and_eq_true_iff.mp H
        rcases box_cases HQ with L|R
        · exact ih L K J.1
        · exact ih R K J.2
      · have J := Bool.and_eq_true_iff.mp H
        rcases box_cases K with L|R
        · exact ih HQ L J.1
        · exact ih HQ R J.2

/-- At depth seven these are the 128 exact-rational initial q tiles,
certified independently over each restriction and joined on closed boundaries. -/
def start (pass : QInterval→QInterval→Bool) (fuel : ℕ) :
    ℕ→QInterval→QInterval→Bool
  | 0, q,m=>explore pass fuel q m
  | n+1,q,m=>start pass fuel n (left q) m && start pass fuel n (right q) m

theorem start_sound (pass : QInterval→QInterval→Bool) (P : ℝ→ℝ→Prop)
    (cert : ∀ {Q M q m}, Holds Q q → Holds M m → m≤q → pass Q M=true → P q m)
    (fuel n : ℕ) {Q M : QInterval} {q m : ℝ}
    (HQ : Holds Q q) (HM : Holds M m) (hmq : m≤q)
    (H : start pass fuel n Q M=true) : P q m := by
  induction n generalizing Q with
  | zero => exact explore_sound pass P cert fuel HQ HM hmq H
  | succ n ih =>
    have J := Bool.and_eq_true_iff.mp H
    rcases box_cases HQ with L|R
    · exact ih L J.1
    · exact ih R J.2

end FranklV22YZEarlyLowerRectangleCover
#print axioms FranklV22YZEarlyLowerRectangleCover.start_sound
