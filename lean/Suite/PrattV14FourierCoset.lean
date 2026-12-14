import Suite.PrattV14FourierEnergy
import Suite.PrattV14FourierIntervalCount

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem scaled_stdChar (d c m : ℕ) [NeZero d] [NeZero c] :
    ZMod.stdAddChar (N:=d*c) ((c*m:ℕ):ZMod (d*c)) =
      ZMod.stdAddChar (N:=d) (m:ZMod d) := by
  have hd : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hc : (c:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,ZMod.toCircle_natCast,ZMod.toCircle_natCast]
  congr 1
  push_cast
  field_simp [hd,hc]
  ring

/-- On an arithmetic Fourier coset modulo d*c, the true oscillating
    sum is a d-point Fourier transform of fixed unit phases. -/
theorem frequencyCoset_equiv_weighted (d c k : ℕ) [NeZero d] [NeZero c]
    (S : Finset ℕ) (b : ZMod d) :
    (∑ m∈S,ZMod.stdAddChar (N:=d*c) ((((k+c*b.val)*m):ℕ):ZMod (d*c))) =
      weightedResidueFourier S (fun m => ZMod.stdAddChar (N:=d*c) (((k*m):ℕ):ZMod (d*c))) b := by
  unfold weightedResidueFourier
  apply Finset.sum_congr rfl
  intro m _
  rw [add_mul,mul_assoc,Nat.cast_add,AddChar.map_add_eq_mul,scaled_stdChar]
  simp only [Nat.cast_mul,ZMod.natCast_zmod_val]

/-- The exact second-moment estimate used after conditioning a frequency to
    a class modulo c, specialized to multiplier labels bounded by 2M.
    Supplied positions need not form a complete interval. -/
theorem frequencyCoset_mean_sq_le (d c k M : ℕ) [NeZero d] [NeZero c]
    (S : Finset ℕ) (hS : ∀ m∈S,m≤2*M) :
    (∑ b : ZMod d,
        ‖∑ m∈S,ZMod.stdAddChar (N:=d*c) ((((k+c*b.val)*m):ℕ):ZMod (d*c))‖^2)/(d:ℝ) ≤
      (S.card:ℝ)*(1+((2*M/d:ℕ):ℝ)) := by
  simp_rw [frequencyCoset_equiv_weighted]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)))).mpr
  have hPhase (m : ℕ) (_ : m∈S) :
      ‖ZMod.stdAddChar (N:=d*c) (((k*m):ℕ):ZMod (d*c))‖≤1 := by
    rw [ZMod.stdAddChar_apply,Circle.norm_coe]
  have H := weightedResidueFourier_energy_le d S _ hPhase
  apply H.trans
  rw [mul_comm _ (d:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have Hcnt := residue_collision_pairs_bound d (2*M) S hS
  exact_mod_cast Hcnt

#print axioms frequencyCoset_equiv_weighted
#print axioms frequencyCoset_mean_sq_le
end
end Pratt
