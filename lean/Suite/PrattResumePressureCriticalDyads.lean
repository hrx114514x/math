import Suite.PrattResumePressureCriticalSeedMass
import Mathlib.Data.Nat.Log

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- Exact dyad of a natural label: the upper endpoint is included,
so the index is the log of s−1 rather than that of s. -/
def prattCriticalDyadIndex (s : ℕ) : ℕ := Nat.log 2 (s-1)

theorem pratt_critical_literal_dyad (s : ℕ) (hs : 2≤s) :
    (2:ℕ)^prattCriticalDyadIndex s<s ∧ s≤2*2^prattCriticalDyadIndex s := by
  have H : 0<s-1 := by omega
  have L := Nat.pow_log_le_self 2 H.ne'
  have U := Nat.lt_pow_succ_log_self (by norm_num : 1<(2:ℕ)) (s-1)
  rw [pow_succ,mul_comm] at U
  unfold prattCriticalDyadIndex
  exact ⟨by omega,by omega⟩

/-- The actual finite dyadic Q family, with no probability or
density assumptions, covers the requested width of log labels. -/
def prattCriticalSeedDyads (X : ℕ) (l : ℝ) : Finset ℕ := by
  classical
  exact ((Finset.range (Nat.log 2 X+1)).image (fun i=>2^i)).filter
    (fun Q=>l≤Real.log (Q:ℝ))

theorem pratt_critical_seed_dyads_cover (X s : ℕ) (l : ℝ)
    (hs : 2≤s) (hX : s≤X) (hL : l+Real.log 2≤Real.log (s:ℝ)) :
    ∃ Q∈prattCriticalSeedDyads X l,Q<s ∧ s≤2*Q := by
  classical
  let i := prattCriticalDyadIndex s
  let Q : ℕ := 2^i
  have L : Q<s := (pratt_critical_literal_dyad s hs).1
  have U : s≤2*Q := (pratt_critical_literal_dyad s hs).2
  have iL : i≤Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num : 1<(2:ℕ)) (L.le.trans hX)
  have Qp : 0<(Q:ℝ) := by dsimp [Q]; positivity
  have E := Real.log_le_log (show 0<(s:ℝ) by exact_mod_cast (by omega : 0<s))
    (show (s:ℝ)≤2*(Q:ℝ) by exact_mod_cast U)
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Qp.ne'] at E
  refine ⟨Q,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le iL),rfl⟩,?_⟩,L,U⟩
  linarith only [hL,E]

theorem pratt_critical_seed_dyads_log_window (X : ℕ) (l : ℝ) {Q : ℕ}
    (hQ : Q∈prattCriticalSeedDyads X l) (hX : 0<X) :
    0<Q ∧ l≤Real.log (Q:ℝ) ∧ Real.log (Q:ℝ)≤Real.log (X:ℝ) := by
  classical
  obtain ⟨hI,hL⟩ := Finset.mem_filter.mp hQ
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hI
  have hP : 0<(2^i:ℕ) := by positivity
  have E : (2:ℕ)^i≤X :=
    (pow_le_pow_right₀ (by norm_num : (1:ℕ)≤2) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
      (Nat.pow_log_le_self 2 hX.ne')
  exact ⟨hP,hL,Real.log_le_log (by exact_mod_cast hP) (by exact_mod_cast E)⟩

theorem pratt_critical_seed_dyads_card (X : ℕ) (l : ℝ) (hX : 0<X) :
    ((prattCriticalSeedDyads X l).card:ℝ)≤1+Real.log (X:ℝ)/Real.log 2 := by
  classical
  have H : (prattCriticalSeedDyads X l).card≤Nat.log 2 X+1 := by
    unfold prattCriticalSeedDyads
    exact (Finset.card_filter_le _ _).trans
      ((Finset.card_image_le).trans_eq (Finset.card_range _))
  have D := Real.log_le_log
    (show 0<(((2:ℕ)^(Nat.log 2 X):ℕ):ℝ) by positivity)
    (show (((2:ℕ)^(Nat.log 2 X):ℕ):ℝ)≤(X:ℝ) by exact_mod_cast Nat.pow_log_le_self 2 hX.ne')
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at D
  have E := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr D
  have F : ((prattCriticalSeedDyads X l).card:ℝ)≤((Nat.log 2 X:ℕ):ℝ)+1 := by exact_mod_cast H
  linarith only [E,F]

#print axioms pratt_critical_seed_dyads_cover
#print axioms pratt_critical_seed_dyads_card
end
end Pratt


