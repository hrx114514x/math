import Suite.PrattV14CarmichaelLcm
import Mathlib.Data.Nat.Totient

namespace Pratt
noncomputable section
set_option maxHeartbeats 500000

@[simp] theorem groupCarmichael_one : groupCarmichael 1=1 := by
  exact Monoid.exp_eq_one_iff.mpr inferInstance

theorem groupCarmichael_le_totient {n : ℕ} (hn : 0<n) :
    groupCarmichael n ≤ n.totient := by
  letI : NeZero n := ⟨hn.ne'⟩
  have h := Group.exponent_dvd_card (G := (ZMod n)ˣ)
  rw [ZMod.card_units_eq_totient] at h
  exact Nat.le_of_dvd (Nat.totient_pos.mpr hn) h

theorem groupCarmichael_decreases {n : ℕ} (hn : 1<n) :
    groupCarmichael n < n :=
  (groupCarmichael_le_totient (by omega)).trans_lt (Nat.totient_lt _ hn)

theorem groupCarmichael_eventually_one {n : ℕ} (hn : 0<n) :
    ∃ k : ℕ,(groupCarmichael^[k]) n=1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases H : n=1
    · exact ⟨0,H⟩
    · have hh : 1<n := by omega
      obtain ⟨k,hk⟩ := ih (groupCarmichael n) (groupCarmichael_decreases hh) (groupCarmichael_pos hn)
      exact ⟨k+1,by rw [Function.iterate_succ_apply,hk]⟩

def groupCarmichaelDepth (n : ℕ) : ℕ := open Classical in
  if H : ∃ k : ℕ, (groupCarmichael^[k]) n=1 then Nat.find H else 0

theorem groupCarmichaelDepth_spec {n : ℕ} (hn : 0<n) :
    (groupCarmichael^[groupCarmichaelDepth n]) n=1 := by
  classical
  rw [groupCarmichaelDepth,dif_pos (groupCarmichael_eventually_one hn)]
  exact Nat.find_spec (groupCarmichael_eventually_one hn)

theorem groupCarmichaelDepth_le_iff {n : ℕ} (hn : 0<n) (k : ℕ) :
    groupCarmichaelDepth n ≤ k ↔ (groupCarmichael^[k]) n=1 := by
  classical
  constructor
  · intro hk
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hk
    rw [hs,add_comm,Function.iterate_add_apply,groupCarmichaelDepth_spec hn]
    clear hs hk k
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply',ih,groupCarmichael_one]
  · intro hk
    rw [groupCarmichaelDepth,dif_pos (groupCarmichael_eventually_one hn)]
    exact Nat.find_min' _ hk

theorem nat_lcm_eq_one_iff (a b : ℕ) : Nat.lcm a b=1 ↔ a=1 ∧ b=1 := by
  constructor
  · intro H
    have hA := Nat.dvd_lcm_left a b
    have hB := Nat.dvd_lcm_right a b
    rw [H,Nat.dvd_one] at hA hB
    exact ⟨hA,hB⟩
  · rintro ⟨rfl,rfl⟩; decide

/-- The *least* true Carmichael hitting time of an lcm is exactly the
    maximum of the two hitting times, valid also for noncoprime inputs. -/
theorem groupCarmichaelDepth_lcm {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    groupCarmichaelDepth (Nat.lcm a b) = max (groupCarmichaelDepth a) (groupCarmichaelDepth b) := by
  have hl : 0<Nat.lcm a b := Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha.ne' hb.ne')
  have hiff (k : ℕ) : groupCarmichaelDepth (Nat.lcm a b) ≤ k ↔
      max (groupCarmichaelDepth a) (groupCarmichaelDepth b) ≤ k := by
    rw [groupCarmichaelDepth_le_iff hl,groupCarmichael_iterate_lcm ha hb,nat_lcm_eq_one_iff,
      max_le_iff,groupCarmichaelDepth_le_iff ha,groupCarmichaelDepth_le_iff hb]
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

#print axioms groupCarmichael_eventually_one
#print axioms groupCarmichaelDepth_lcm
end
end Pratt
