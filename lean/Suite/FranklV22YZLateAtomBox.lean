import Suite.FranklV22YZLateOuterNumeratorBoxes
import Suite.FranklV22YZLateOuterMixedBoxes
import Suite.FranklV22YZLateOuterPairBoxes

namespace FranklV22YZLateAtomBox
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZEarlyOrientationTile (runQ runR run_ok)
open FranklV22YZLateOuterNumerator (A0_antitone_actual)
open FranklV22YZLateOuterMixedBoxes
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV10MaskedConstants (bitEntropy)

def closedEntropyBox (X : QInterval) : Option QInterval :=
  match runQ X X [.q,.apply .ent 0 0] [] with
  | some (V::_) => some V
  | _ => none

theorem closedEntropyBox_sound {X B : QInterval} {x : ℝ} (HX : Holds X x)
    (H : closedEntropyBox X=some B) : Holds B (bitEntropy x) := by
  unfold closedEntropyBox at H
  cases A : runQ X X [.q,.apply .ent 0 0] [] with
  | none => simp [A] at H
  | some ys =>
    cases ys with
    | nil => simp [A] at H
    | cons V tl =>
      have E : V=B := by simpa only [A,Option.some.injEq] using H
      have D := run_ok [.q,.apply .ent 0 0] HX HX List.Forall₂.nil A
      change List.Forall₂ Holds (V::tl) (FranklV22ShiftEntropyConcave.h x::x::[]) at D
      rw [←E,bitEntropy_eq_bin,←FranklV22ShiftLateScalar.h_eq_bin]
      cases D with
      | cons v _ => exact v

theorem A0_antitone_closed : AntitoneOn A0 (Set.Ioc (0:ℝ) 1) := by
  intro x X y Y XY
  by_cases E : y=1
  · rw [E,show A0 1=0 by simp [A0,bitEntropy_eq_bin]]
    unfold A0
    rw [bitEntropy_eq_bin]
    exact div_nonneg (binEntropy_nonneg X.1.le X.2) X.1.le
  · have Y1 := lt_of_le_of_ne Y.2 E
    exact A0_antitone_actual ⟨X.1,XY.trans_lt Y1⟩ ⟨Y.1,Y1⟩ XY

def A0Box (X : QInterval) : Option QInterval := do
  if 0<X.lo ∧ X.lo≤X.hi ∧ X.hi≤1 then
    let h ← closedEntropyBox (point X.hi)
    let l ← closedEntropyBox (point X.lo)
    return ⟨(rdiv h (point X.hi)).lo,(rdiv l (point X.lo)).hi⟩
  else none

theorem A0Box_sound {X A : QInterval} {x : ℝ} (HX : Holds X x)
    (H : A0Box X=some A) : Holds A (A0 x) := by
  unfold A0Box at H
  split at H
  · next ht =>
    cases U : closedEntropyBox (point X.hi) with
    | none => simp [U] at H
    | some B =>
      cases L : closedEntropyBox (point X.lo) with
      | none => simp [U,L] at H
      | some C =>
        have E : (⟨(rdiv B (point X.hi)).lo,(rdiv C (point X.lo)).hi⟩:QInterval)=A :=
          by simpa [U,L] using H
        have U' := rdiv_ok (closedEntropyBox_sound (point_ok X.hi) U) (point_ok X.hi)
          (show 0<(point X.hi).lo from ht.1.trans_le ht.2.1)
        have L' := rdiv_ok (closedEntropyBox_sound (point_ok X.lo) L) (point_ok X.lo) ht.1
        have ML : (X.lo:ℝ)∈Set.Ioc 0 1 := ⟨Rat.cast_pos.mpr ht.1,(Rat.cast_le.mpr ht.2.1).trans
          (by exact_mod_cast ht.2.2)⟩
        have MU : (X.hi:ℝ)∈Set.Ioc 0 1 := ⟨ML.1.trans_le (Rat.cast_le.mpr ht.2.1),by exact_mod_cast ht.2.2⟩
        have MX : x∈Set.Ioc 0 1 := ⟨ML.1.trans_le HX.1,HX.2.trans MU.2⟩
        rw [←E]
        exact ⟨U'.1.trans (A0_antitone_closed MX MU HX.2), (A0_antitone_closed ML MX HX.1).trans L'.2⟩
  · contradiction

def atomSiteLower (AI G M K Tau Delta Beta Eta X : QInterval) : Option ℚ := do
  if 0<M.lo ∧ 0<X.lo then
    let B ← A0Box (sqI X)
    let A ← A0Box X
    let P ← mixedPriceLower (rdiv X M) (sub B K) Tau (point 0.09) Delta M
    return (sub (rmul AI B) (rmul Beta A)).lo+(rmul G (point P)).lo+(rdiv (rmul Eta M) X).lo
  else none

theorem atomSiteLower_sound {AI G M K Tau Delta Beta Eta X : QInterval}
    {α γ m k τ δ β η x : ℝ} {l : ℚ}
    (hA : Holds AI α) (hG : Holds G γ) (hM : Holds M m) (hK : Holds K k)
    (hT : Holds Tau τ) (hD : Holds Delta δ) (hB : Holds Beta β) (hE : Holds Eta η)
    (hX : Holds X x) (gp : 0≤γ)
    (H : atomSiteLower AI G M K Tau Delta Beta Eta X=some l) :
    (l:ℝ)≤atomicSite α γ m k τ δ β η x := by
  unfold atomSiteLower at H
  split at H
  · next hp =>
    cases EB : A0Box (sqI X) with
    | none => simp [EB] at H
    | some B =>
      cases EA : A0Box X with
      | none => simp [EB,EA] at H
      | some A =>
        cases EP : mixedPriceLower (rdiv X M) (sub B K) Tau (point 0.09) Delta M with
        | none => simp [EB,EA,EP] at H
        | some P =>
          have Eq : (sub (rmul AI B) (rmul Beta A)).lo+(rmul G (point P)).lo+
              (rdiv (rmul Eta M) X).lo=l := by simpa [EB,EA,EP] using H
          have HBB := A0Box_sound (sqI_ok hX) EB
          simp only [pow_two] at HBB
          have HAA := A0Box_sound hX EA
          have RL := mixedPriceLower_sound (rdiv_ok hX hM hp.1) (sub_ok HBB hK) hT
            (point_ok 0.09) hD hM (div_pos (posH hX hp.2) (posH hM hp.1)) EP
          rw [←Eq]
          push_cast
          have a := (sub_ok (rmul_ok hA HBB) (rmul_ok hB HAA)).1
          have b := (rmul_ok hG (point_ok P)).1.trans (mul_le_mul_of_nonneg_left RL gp)
          have c := (rdiv_ok (rmul_ok hE hM) hX hp.2).1
          unfold atomicSite
          rw [Rat.cast_ofScientific] at b
          linarith only [a,b,c]
  · contradiction

end FranklV22YZLateAtomBox
#print axioms FranklV22YZLateAtomBox.atomSiteLower_sound
