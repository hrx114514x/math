import Suite.PrattResumeMultiplierScaleBounds
import Mathlib.Data.Nat.Log

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Every actual multiplier ≥2 is covered by the manuscript's exact
    logarithmic multiplier bands. -/
theorem pratt_multiplier_index_cover (m : ℕ) (hm : 2 ≤ m) :
    ∃ i,m∈prattMultiplierIndex i := by
  let a := Nat.log 2 m
  let i := Nat.log 2 a
  have ha : 0 < a := Nat.log_pos (by decide) hm
  have h1 : 2^i ≤ a := Nat.pow_log_le_self _ ha.ne'
  have hp : 0 < m := by omega
  have h2 : 2^a ≤ m := Nat.pow_log_le_self _ hp.ne'
  have HU : a < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide) a
  have HU' : m < 2^(a+1) := Nat.lt_pow_succ_log_self (by decide) m
  exact ⟨i,Finset.mem_Ico.mpr
    ⟨(pow_le_pow_right₀ (by decide : (1:ℕ)≤2) h1).trans h2,
    HU'.trans_le (pow_le_pow_right₀ (by decide : (1:ℕ)≤2) HU)⟩⟩

/-- A single finite index cap accommodates every multiplier with a
    prescribed logarithmic upper bound. -/
theorem pratt_multiplier_finite_cap (V : ℝ) (hV : Real.log 2≤V) :
    ∃ N : ℕ, prattScale N≤V ∧ ∀ m : ℕ,2 ≤ m → Real.log (m:ℝ)≤V →
      ∃ i≤N,m∈prattMultiplierIndex i := by
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  let m₀ := ⌊V/c⌋₊
  let N := Nat.log 2 m₀
  have hm₀ : 1 ≤ m₀ := Nat.le_floor (by
    rw [Nat.cast_one]
    exact (le_div_iff₀ hc).mpr (by simpa using hV))
  have hm₀' : (m₀:ℝ)≤V/c := Nat.floor_le (div_nonneg (hc.le.trans hV) hc.le)
  refine ⟨N,?_,?_⟩
  · have H : (2:ℝ)^N≤m₀ := by
      exact_mod_cast (Nat.pow_log_le_self 2 (show m₀≠0 by omega))
    exact (le_div_iff₀ hc).mp (H.trans hm₀')
  · intro m hm hlog
    obtain ⟨i,hi⟩:=pratt_multiplier_index_cover m hm
    have H := (prattMultiplierIndex_log_range i m hi).2.1.trans hlog
    have Hi : (2:ℝ)^i≤V/c := (le_div_iff₀ hc).mpr H
    have H₂ : (2:ℕ)^i ≤ m₀ := Nat.le_floor (by exact_mod_cast Hi)
    exact ⟨i,Nat.le_log_of_pow_le (by decide : 1<(2:ℕ)) H₂,hi⟩

theorem pratt_multiplier_local_cover (V F : ℝ) (Y : ℕ) (hV : Real.log 2≤V)
    (hCap : V≤F*Real.log (Y:ℝ)) :
    ∃ N : ℕ,prattScale N≤V ∧ ∀ m : ℕ,2 ≤ m → Real.log (m:ℝ)≤V →
      m∈(Finset.range (N+1)).biUnion
        (fun i=>if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅) := by
  classical
  obtain ⟨N,hN,H⟩:=pratt_multiplier_finite_cap V hV
  refine ⟨N,hN,fun m hm hmV=>?_⟩
  obtain ⟨i,hi,hmI⟩:=H m hm hmV
  have hOK := (prattMultiplierIndex_log_range i m hmI).2.1.trans (hmV.trans hCap)
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),by rwa [if_pos hOK]⟩

#print axioms pratt_multiplier_local_cover
end
end Pratt
