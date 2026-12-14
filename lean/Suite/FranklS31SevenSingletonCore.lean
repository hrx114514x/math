import Suite.FranklS31TightRowOne
import Suite.FranklS31AllOriginalRankDebits
import Suite.FranklS31OriginalDebitDifference

namespace FranklS31SevenSingleton
open Set
open FranklS31Directed
open FranklS31TightRowOne (E C sq a0 V m z energy M k0 hdelta charge feat P constantAtSourceMean entropyPrice)
open FranklS31AllOriginalRankDebits
open FranklS31OriginalDebitDifference

structure Stripe where
  tau : ℚ
  eta : ℚ
  ξ : ℚ
  fl : ℚ
  fh : ℚ
  debitAllowance : ℚ

def stripe : Fin 7→Stripe := ![
  ⟨0.6465265,0.0099858,0.0099923,0.094,0.113,0.0018⟩,
  ⟨0.6613581,0.0319938,0.0002487,0.113,0.122,0.007⟩,
  ⟨0.6730630,0.0588161,-0.0002038,0.122,0.131,0.007⟩,
  ⟨0.6865612,0.0938726,-0.0000043,0.131,0.140,0.007⟩,
  ⟨0.6961702,0.1293863,-0.0000288,0.140,0.148,0.007⟩,
  ⟨0.7019088,0.1560032,0.1987613,0.148,0.153,0.007⟩,
  ⟨0.7048162,0.1733109,0.4129142,0.153,0.158,0.007⟩]

def num (j : Fin 7) (q : E) : E :=
  let S := stripe j
  let τ := C S.tau
  let η := C S.eta
  let k := k0-C (originalSeven j).κ
  let shift := 2*charge/(m*τ+(.sqrt (sq (m*τ)-charge)))
  let price := fun u : E =>
    let d := u-C ((S.fl+S.fh)/2)
    sq d/C 0.015095317+C S.ξ*d
  let fixed := (constantAtSourceMean+C (-0.27940238638))/z+(2*M-entropyPrice/m)*a0 q+
    M+C 0.87125+C 0.78112610634+energy*(k-sq τ)-η-
    Expr.join (price (C S.fl)) (price (C S.fh))
  let u := Expr.sqrt (a0 (sq q)-k)
  let common := 2*τ*u+(Expr.meet 0 (hdelta-shift*u))/m
  let qsite := -2*M*V q-P (sq q)+energy*common+η*m/q
  z*(fixed+qsite+price (feat q))

def expression (j : Fin 7) : E := num j (.coord 0)
def goal (j : Fin 7) : ℚ := (originalSeven j).upperDebit-(stripe j).debitAllowance
def tile (i : ℕ) : Nat→Box
  | 0 => ⟨0.85248+(i:ℚ)*0.000195,0.85248+((i:ℚ)+1)*0.000195⟩
  | _ => Box.point 0

def rawCheck (j : Fin 7) (i : ℕ) : Bool :=
  let v := (expression j).interval (tile i)
  v.1 && decide (goal j≤v.2.lo)

def check (j : Fin 7) : Bool := (List.range 16).all (rawCheck j)

private theorem uniform_grid_covers (a d q : ℝ) (n : ℕ) (hd : 0≤d)
    (hn : 0<n) (hl : a≤q) (hh : q≤a+n*d) :
    ∃ i : ℕ, i<n ∧ a+i*d≤q ∧ q≤a+(i+1)*d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : q≤a+n*d
    · by_cases h0 : n=0
      · subst n
        refine ⟨0,by omega,by simpa using hl,?_⟩
        simpa using hh
      · obtain ⟨i,hi,h₁,h₂⟩ := ih (Nat.pos_of_ne_zero h0) h
        exact ⟨i,Nat.lt_succ_of_lt hi,h₁,h₂⟩
    · refine ⟨n,Nat.lt_succ_self n,(le_of_not_ge h),?_⟩
      simpa [Nat.cast_succ] using hh

def env (q : ℝ) : ℕ→ℝ
  | 0 => q
  | _ => 0

/-- Directed arithmetic soundness on every cell of the full q stripe.
This theorem is kernel-only conditional on the Boolean witness. -/
theorem verified_cells_yield_full_singleton {j : Fin 7} (hChecked : check j=true) {q : ℝ}
    (hq : q∈Set.Icc (0.85248:ℝ) 0.8556) :
    (goal j:ℝ)≤(expression j).real (env q) := by
  obtain ⟨i,hi,jl,jh⟩ := uniform_grid_covers 0.85248 0.000195 q 16 (by norm_num) (by omega)
    hq.1 (by convert hq.2 using 1 <;> norm_num)
  have henv (k : Nat) : (tile i k).Holds (env q k) := by
    rcases k with _|k
    · unfold tile Box.Holds env
      push_cast
      exact ⟨jl,jh⟩
    · change (Box.point (0:ℚ)).Holds (0:ℝ)
      simpa only [Rat.cast_zero] using holds_point (0:ℚ)
  have hcell : rawCheck j i=true := (List.all_eq_true.mp hChecked) i (List.mem_range.mpr hi)
  have hvals : ((expression j).interval (tile i)).1=true ∧ goal j≤((expression j).interval (tile i)).2.lo := by
    simpa only [rawCheck,Bool.and_eq_true,decide_eq_true_eq] using hcell
  have H := interval_sound _ _ _ henv hvals.1
  exact ((Rat.cast_le (K:=ℝ)).2 hvals.2).trans H.1

/-- Conditional kernel-audited transport. The actual unconditional
result below invokes one native Boolean witness for each stripe. -/
theorem verified_cells_yield_literal_net {j : Fin 7} (hChecked : check j=true) {q : ℝ}
    (hq : q∈Set.Icc (0.85248:ℝ) 0.8556) :
    -((stripe j).debitAllowance:ℝ)≤(expression j).real (env q)-exactDebit ((originalSeven j).κ:ℝ) := by
  have H := verified_cells_yield_full_singleton hChecked hq
  unfold goal at H
  rw [Rat.cast_sub] at H
  linarith only [H,exact_seven_debit_upper j]


end FranklS31SevenSingleton
#print axioms FranklS31SevenSingleton.verified_cells_yield_full_singleton
#print axioms FranklS31SevenSingleton.verified_cells_yield_literal_net
