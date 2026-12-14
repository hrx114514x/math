import Suite.FranklV22YZLateAtomBox

namespace FranklV22YZLateWeightBox
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAtomBox

def unitBox : QInterval := ⟨0,1⟩
def intersectUnit (W : QInterval) : QInterval := ⟨max 0 W.lo,min 1 W.hi⟩

def weightBox (Q X Y : QInterval) : QInterval :=
  match A0Box Q, A0Box X, A0Box Y with
  | some e,some a,some b =>
    let W := sub a b
    if 0<W.lo then intersectUnit (rdiv (sub e b) W) else unitBox
  | _,_,_ => unitBox

theorem weightBox_closed (Q X Y : QInterval) : 0≤(weightBox Q X Y).lo ∧ (weightBox Q X Y).hi≤1 := by
  unfold weightBox
  split
  · dsimp only
    split
    · exact ⟨le_max_left _ _,min_le_left _ _⟩
    · norm_num [unitBox]
  · norm_num [unitBox]

theorem intersectUnit_sound {W : QInterval} {w : ℝ} (H : Holds W w)
    (W0 : w∈Icc (0:ℝ) 1) : Holds (intersectUnit W) w := by
  unfold Holds intersectUnit
  push_cast
  exact ⟨max_le W0.1 H.1,le_min W0.2 H.2⟩

theorem weightBox_sound {Q X Y : QInterval} {q x y w : ℝ}
    (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y) (W : w∈Icc (0:ℝ) 1)
    (E : w*A0 x+(1-w)*A0 y=A0 q) : Holds (weightBox Q X Y) w := by
  have trivial : Holds unitBox w := by simpa [Holds,unitBox] using W
  unfold weightBox
  split
  · next F A B hF hA hB =>
    dsimp only
    split
    · next pos =>
      have D := sub_ok (A0Box_sound HX hA) (A0Box_sound HY hB)
      have P := rdiv_ok (sub_ok (A0Box_sound HQ hF) (A0Box_sound HY hB)) D pos
      have En : (A0 q-A0 y)/(A0 x-A0 y)=w := by
        apply (div_eq_iff (posH D pos).ne').2
        rw [←E]
        ring
      rw [En] at P
      exact intersectUnit_sound P W
    · exact trivial
  · exact trivial

end FranklV22YZLateWeightBox
#print axioms FranklV22YZLateWeightBox.weightBox_sound
