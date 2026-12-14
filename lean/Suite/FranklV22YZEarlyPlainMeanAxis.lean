import Suite.FranklV22YZEarlyLowerOneAxisCenter
import Suite.FranklV22YZEarlyLowerNumericCell

namespace FranklV22YZEarlyPlainMeanAxis
open Real Set FranklV22YZIntervals FranklV22YZEarlyOrientationTile
open FranklV22YZEarlyOrientationSymbolic
open FranklV22YZEarlyActualJet (Jet)
open FranklV22YZEarlyDirectedFull (official officialData qData actual_qData)
open FranklV22YZEarlyNumericalFidelity (officialFit_eq_literal officialTransfer_eq_literal)
open FranklV22YZEarlyRawTransfer
open FranklV22YZEarlyActualJetSourceBridge FranklV22YZEarlyActualJetMeanMonotone
open FranklV22YZEarlyLowerOneAxisCenter
open FranklV22YZEarlyLowerNumericCell
set_option maxRecDepth 10000
set_option maxHeartbeats 3900000

private abbrev Input := FranklV22YZEarlyDirectedFull.Instr
private noncomputable abbrev evalInput := FranklV22YZEarlyDirectedFull.runR

private def opOf : FranklV22YZEarlyDirectedFull.Op → Op
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .log => .log
  | .ent => .ent

private def convert : Input → Instr
  | .q => .q
  | .m => .m
  | .const v => .const v
  | .apply o i j => .apply (opOf o) i j

open Lean Meta in
elab "plain_lookup%" : term =>
  mkConstWithFreshMVarLevels (Name.str (Name.str
    (Name.num `_private.Suite.FranklV22YZEarlyDirectedFull 0)
    "FranklV22YZEarlyDirectedFull") "getOr")

private theorem lookup_eq (z : ℝ) (xs : List ℝ) (k : ℕ) :
    tile_lookup% z xs k = plain_lookup% z xs k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => cases k with
    | zero => rfl
    | succ n => exact ih n

private theorem convert_eval (q m : ℝ) (is : List Input) (xs : List ℝ) :
    runR q m (is.map convert) xs = evalInput q m is xs := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, runR, ih]
    simp only [evalInput, FranklV22YZEarlyDirectedFull.runR]
    congr 2
    cases i with
    | q => rfl
    | m => rfl
    | const v => rfl
    | apply o i j =>
      let a := tile_lookup% 0 xs i
      let b := tile_lookup% 0 xs j
      let A := plain_lookup% (0:ℝ) xs i
      let B := plain_lookup% (0:ℝ) xs j
      have ea : a=A := lookup_eq 0 xs i
      have eb : b=B := lookup_eq 0 xs j
      cases o
      · change a+b=A+B; rw [ea,eb]
      · change a-b=A-B; rw [ea,eb]
      · change a*b=A*B; rw [ea,eb]
      · change a/b=A/B; rw [ea,eb]
      · change Real.log a=Real.log A; rw [ea]
      · change FranklV22ShiftEntropyConcave.h a=FranklV22ShiftEntropyConcave.h A; rw [ea]

/-- The fitted plain score is the last entry of this exact smooth prefix
of the official tape. The omitted suffix only prepends later scores. -/
def fittedPlainTape : List Instr := (official.take 148).map convert

private theorem runR_append_exact (q m : ℝ) (a b : List Input) (xs : List ℝ) :
    evalInput q m (a++b) xs=evalInput q m b (evalInput q m a xs) := by
  induction a generalizing xs with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, evalInput, FranklV22YZEarlyDirectedFull.runR]
    exact ih _

private theorem runR_suffix_preserves_input (q m z : ℝ)
    (is : List Input) (xs : List ℝ) (k : ℕ) :
    tile_lookup% z (evalInput q m is xs) (is.length+k)=tile_lookup% z xs k := by
  induction is generalizing xs k with
  | nil => simp only [evalInput, FranklV22YZEarlyDirectedFull.runR,List.length_nil,Nat.zero_add]
  | cons i is ih =>
    simp only [evalInput, FranklV22YZEarlyDirectedFull.runR]
    have h : (i::is).length+k=is.length+(k+1) := by simp only [List.length_cons]; omega
    rw [h,ih] <;> rfl

theorem fittedPlain_exact (q m : ℝ) :
    valueOf fittedPlainTape q m=fitted q m := by
  let p := official.take 148
  let tail := official.drop 148
  have H : p++tail=official := List.take_append_drop 148 official
  have L : tail.length=114 := by decide +kernel
  have T : tile_lookup% 0 (evalInput q m official []) 114 =
      tile_lookup% 0 (evalInput q m p []) 0 := by
    rw [←L,←H,runR_append_exact]
    exact (by simpa only [Nat.add_zero] using
      runR_suffix_preserves_input q m 0 tail (evalInput q m p []) 0)
  change (runR q m (p.map convert) []).headD 0=fitted q m
  have hhead (xs : List ℝ) : xs.headD 0=tile_lookup% 0 xs 0 := by cases xs <;> rfl
  rw [convert_eval,hhead,←T]
  rw [lookup_eq]
  exact officialFit_eq_literal q m

/-- Plain branch with the actual positive mean derivative and the
tight one-axis center. The transfer sign remains a separately
checked literal reference coefficient. -/
def plainMeanAxisPass (Q M : QInterval) : Bool :=
  match qData Q M with
  | none => false
  | some B =>
    decide (0≤B.2.1.lo ∧ 0<B.2.2.2.lo) &&
      (decide (0<B.1.lo) ||
        match runHead fittedPlainTape (liftSeeds Q 0) (liftSeeds M 1) with
        | none => false
        | some J =>
          decide (0≤J.der.lo) &&
            match oneAxisCenter fittedPlainTape Q M.lo with
            | none => false
            | some V => decide (0<V.lo))

theorem plainMeanAxisPass_sound {Q M : QInterval} {q m : ℝ}
    (hQ : Holds Q q) (hM : Holds M m) (qI : q∈Ioo (0.09:ℝ) 1)
    (h : plainMeanAxisPass Q M=true) : ExactCell q m := by
  unfold plainMeanAxisPass at h
  cases R : qData Q M with
  | none => simp [R] at h
  | some B =>
    rcases B with ⟨a,b,c,d⟩
    rw [R] at h
    have K := Bool.and_eq_true_iff.mp h
    obtain ⟨N,V⟩ := of_decide_eq_true K.1
    have D := actual_qData hQ hM R
    have T0 : 0≤(officialData q m).2.1 :=
      (Rat.cast_nonneg.mpr N).trans D.2.1.1
    have V0 : 0<(officialData q m).2.2.2 :=
      (show (0:ℝ)<(d.lo:ℝ) by exact_mod_cast V).trans_le D.2.2.2.1
    have T : 0≤transfer q m := by
      rwa [←officialTransfer_eq_literal q m qI V0]
    refine Or.inl ?_
    rw [plainPaid,min_eq_left T,zero_mul,add_zero]
    rcases Bool.or_eq_true_iff.mp K.2 with k | k
    · rw [←officialFit_eq_literal q m]
      exact (show (0:ℝ)<(a.lo:ℝ) by exact_mod_cast (of_decide_eq_true k : (0:ℚ)<a.lo)).trans_le D.1.1
    · cases J : runHead fittedPlainTape (liftSeeds Q 0) (liftSeeds M 1) with
      | none => simp [J] at k
      | some W =>
        rw [J] at k
        have K' := Bool.and_eq_true_iff.mp k
        cases C : oneAxisCenter fittedPlainTape Q M.lo with
        | none => simp [C] at K'
        | some V =>
          have vpCheck : decide (0<V.lo)=true := by simpa [C] using K'.2
          have vp : 0<V.lo := of_decide_eq_true vpCheck
          have M₀ : Holds M (M.lo:ℝ) := ⟨le_rfl,hM.1.trans hM.2⟩
          have H := mean_mono_of_actual_source_jet fittedPlainTape hQ M₀ hM hM.1
            J (of_decide_eq_true K'.1)
          have x := oneAxisCenter_sound hQ C
          rw [←fittedPlain_exact q m]
          exact (show (0:ℝ)<(V.lo:ℝ) by exact_mod_cast vp).trans_le (x.1.trans H)

end FranklV22YZEarlyPlainMeanAxis

#print axioms FranklV22YZEarlyPlainMeanAxis.plainMeanAxisPass_sound
