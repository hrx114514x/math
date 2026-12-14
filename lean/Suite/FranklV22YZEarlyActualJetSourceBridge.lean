import Suite.FranklV22YZEarlyActualJetProgram
import Suite.FranklV22YZEarlyLowerSmooth

namespace FranklV22YZEarlyActualJetSourceBridge
open FranklV22YZIntervals FranklV22YZEarlyActualJet FranklV22YZEarlyActualCenter
open FranklV22YZEarlyActualJetProgram
open FranklV22YZEarlyOrientationTile (Instr recordOutputs)
open Lean Meta in
elab "actual_tile_lookup%" : term =>
  mkConstWithFreshMVarLevels (Name.str (Name.str (Name.num `_private.Suite.FranklV22YZEarlyOrientationTile 0)
    "FranklV22YZEarlyOrientationTile") "getOr")

private theorem comm_eval_lookup (xs : List (ℝ → ℝ)) (i : ℕ) (x : ℝ) :
    getOr (fun _ => 0) xs i x = actual_tile_lookup% 0 (xs.map (fun f => f x)) i := by
  induction xs generalizing i with
  | nil => rfl
  | cons f xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem comm_eval_run (code : List Instr) (f g : ℝ→ℝ) (xs : List (ℝ→ℝ)) (x : ℝ) :
    (runR f g (code.map Cmd.base) xs).map (fun k => k x) =
      FranklV22YZEarlyOrientationTile.runR (f x) (g x) code (xs.map (fun k => k x)) := by
  induction code generalizing xs with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,runR,ih,List.map_cons,FranklV22YZEarlyOrientationTile.runR]
    congr 2
    cases i with
    | q => rfl
    | m => rfl
    | const k => rfl
    | apply o j k =>
      change opR o (getOr (fun _ => 0) xs j x) (getOr (fun _ => 0) xs k x) = _
      rw [comm_eval_lookup,comm_eval_lookup]
      cases o <;> rfl

noncomputable def valueOf (code : List Instr) (q m : ℝ) : ℝ :=
  (FranklV22YZEarlyOrientationTile.runR q m code []).headD 0

theorem function_head_is_value (code : List Instr) (f g : ℝ→ℝ) :
    (runR f g (code.map Cmd.base) []).headD (fun _ => 0) =
      fun x => valueOf code (f x) (g x) := by
  funext x
  have E := comm_eval_run code f g [] x
  simp only [List.map_nil] at E
  change _ = (FranklV22YZEarlyOrientationTile.runR (f x) (g x) code []).headD 0
  rw [← E]
  cases runR f g (code.map Cmd.base) [] <;> rfl

def liftSeeds (Q : QInterval) (d : ℚ) : Jet := ⟨Q,point d⟩

theorem fixed_seed {Q : QInterval} {q : ℝ} (H : Holds Q q) (x : ℝ) :
    Sem (liftSeeds Q 0) (fun _ => q) x :=
  ⟨H,0,(by simpa using (point_ok (0:ℚ))),hasDerivAt_const x q⟩

theorem moving_seed {Q : QInterval} {q : ℝ} (H : Holds Q q) :
    Sem (liftSeeds Q 1) id q :=
  ⟨H,1,(by simpa using (point_ok (1:ℚ))),hasDerivAt_id q⟩

def runHead (code : List Instr) (Q M : Jet) : Option Jet :=
  (runJ Q M (code.map Cmd.base) []).map (fun a => a.headD (constJ 0))

private theorem headD_sem {xs : List Jet} {ys : List (ℝ → ℝ)} {x : ℝ}
    (h : List.Forall₂ (fun a f => Sem a f x) xs ys) :
    Sem (xs.headD (constJ 0)) (ys.headD (fun _ => 0)) x := by
  cases h with
  | nil => simpa using const_ok 0 x
  | cons p _ => exact p

theorem run_head_sem (code : List Instr) {Q M : Jet} {f g : ℝ → ℝ} {x : ℝ}
    (hf : Sem Q f x) (hg : Sem M g x) {O : Jet} (cert : runHead code Q M = some O) :
    Sem O (fun z => valueOf code (f z) (g z)) x := by
  unfold runHead at cert
  cases R : runJ Q M (code.map Cmd.base) [] with
  | none => simp [R] at cert
  | some xs =>
    rw [R] at cert
    have e : xs.headD (constJ 0)=O := Option.some.inj cert
    have h := run_ok (code.map Cmd.base) hf hg List.Forall₂.nil R
    rw [←function_head_is_value]
    subst O
    exact headD_sem h

/-- The actual result from the two source seeds and the center seed.
Any successful source-shaped program receives a signed enclosure. -/
theorem three_runs_certify_centered_bounds
    (code : List Instr) (Q M : QInterval) (cq cm : ℚ) (q m : ℝ)
    (hq : Holds Q q) (hm : Holds M m) (cQ : Holds Q (cq:ℝ)) (cM : Holds M (cm:ℝ))
    {V Dq Dm : Jet}
    (v : runHead code (liftSeeds (point cq) 0) (liftSeeds (point cm) 0) = some V)
    (dq : runHead code (liftSeeds Q 1) (liftSeeds M 0) = some Dq)
    (dm : runHead code (liftSeeds Q 0) (liftSeeds M 1) = some Dm) :
    Holds (centered V.val Dq.der Dm.der Q M cq cm) (valueOf code q m) := by
  apply actual_two_axis_centered_range (valueOf code) hq hm cQ cM
  · exact (run_head_sem code (fixed_seed (point_ok cq) 0) (fixed_seed (point_ok cm) 0) v).1
  · intro x y hx hy
    exact (run_head_sem code (moving_seed hx) (fixed_seed hy x) dq).2
  · intro x y hx hy
    exact (run_head_sem code (fixed_seed hx y) (moving_seed hy) dm).2

theorem actual_original_fitted_score_has_sound_centered_range
    (Q M : QInterval) (cq cm : ℚ) (q m : ℝ)
    (hq : Holds Q q) (hm : Holds M m) (cQ : Holds Q (cq:ℝ)) (cM : Holds M (cm:ℝ))
    {V Dq Dm : Jet}
    (v : runHead FranklV22YZEarlyLowerSmooth.scoreProgram
        (liftSeeds (point cq) 0) (liftSeeds (point cm) 0) = some V)
    (dq : runHead FranklV22YZEarlyLowerSmooth.scoreProgram
        (liftSeeds Q 1) (liftSeeds M 0) = some Dq)
    (dm : runHead FranklV22YZEarlyLowerSmooth.scoreProgram
        (liftSeeds Q 0) (liftSeeds M 1) = some Dm) :
    Holds (centered V.val Dq.der Dm.der Q M cq cm) (recordOutputs q m).1 := by
  rw [←FranklV22YZEarlyLowerSmooth.exact_smooth_score q m]
  exact three_runs_certify_centered_bounds _ _ _ _ _ _ _ hq hm cQ cM v dq dm

end FranklV22YZEarlyActualJetSourceBridge

#print axioms FranklV22YZEarlyActualJetSourceBridge.actual_original_fitted_score_has_sound_centered_range
