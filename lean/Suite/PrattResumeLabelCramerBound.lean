import Suite.PrattResumeLabelHughesInterface
import Suite.PrattResumeMertensPrefix

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_label_cramer_bound (w : ℝ) (hw : 2≤w) (n : ℕ) :
    0≤prattLabelCramer w n ∧ prattLabelCramer w n≤Real.exp 8*(1+Real.log w) := by
  classical
  let N := ⌊w⌋₊
  let P := (Finset.range (N+1)).filter Nat.Prime
  have hN : 2≤N := Nat.le_floor (by exact_mod_cast hw)
  have hPrime (p : ℕ) (hp : p∈P) : p.Prime ∧ p≤N := by
    obtain ⟨h₁,h₂⟩:=Finset.mem_filter.mp hp
    exact ⟨h₂,Nat.le_of_lt_succ (Finset.mem_range.mp h₁)⟩
  have hMertens := pratt_mertens_prefix_lower P N hN hPrime
  have hNreal : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hPos (p : ℕ) (hp : p∈P) : 0<(p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (hPrime p hp).1.one_lt)
  have hInv : (∏ p∈P,(1-1/(p:ℝ)))⁻¹≤Real.exp 8*(1+Real.log (N:ℝ)) := by
    have hL : 0<1+Real.log (N:ℝ) := by
      have H := Real.log_nonneg (show 1≤(N:ℝ) by exact_mod_cast (show 1≤N by omega))
      linarith
    have H := inv_anti₀ (div_pos (Real.exp_pos _) hL) hMertens
    rwa [inv_div,Real.exp_neg,div_inv_eq_mul,mul_comm] at H
  have Hprod : ∏ p∈P,(p:ℝ)/((p:ℝ)-1) = (∏ p∈P,(1-1/(p:ℝ)))⁻¹ := by
    rw [←Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpp : 0<(p:ℝ) := by exact_mod_cast (hPrime p hp).1.pos
    have HH : 1-1/(p:ℝ)=((p:ℝ)-1)/(p:ℝ) := by field_simp
    rw [HH,inv_div]
  have Hfirst : (∏ p∈P,if p∣n then 0 else (p:ℝ)/((p:ℝ)-1))≤
      ∏ p∈P,(p:ℝ)/((p:ℝ)-1) := by
    apply Finset.prod_le_prod
    · intro p hp
      split
      · exact le_rfl
      · exact div_nonneg (by positivity) (hPos p hp).le
    · intro p hp
      split
      · exact div_nonneg (by positivity) (hPos p hp).le
      · exact le_rfl
  have Hnon : 0≤prattLabelCramer w n := by
    unfold prattLabelCramer
    apply Finset.prod_nonneg
    intro p hp
    split
    · exact le_rfl
    · exact div_nonneg (by positivity) (hPos p hp).le
  refine ⟨Hnon,?_⟩
  change (∏ p∈P,if p∣n then 0 else (p:ℝ)/((p:ℝ)-1))≤_
  have HInv' : (∏ p∈P,(p:ℝ)/((p:ℝ)-1))≤Real.exp 8*(1+Real.log (N:ℝ)) := Hprod ▸ hInv
  exact Hfirst.trans (HInv'.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (Real.log_le_log hNreal (Nat.floor_le (by linarith))) _) (Real.exp_pos _).le))

theorem pratt_label_von_mangoldt_bound (n : ℕ) (hn : 1<n) :
    0≤prattLabelVonMangoldt n ∧ prattLabelVonMangoldt n≤Real.log (n:ℝ) := by
  unfold prattLabelVonMangoldt
  by_cases H : IsPrimePow n
  · rw [if_pos H]
    have hmin : 1≤n.minFac := (Nat.minFac_prime (by omega : n≠1)).one_lt.le
    exact ⟨Real.log_nonneg (by exact_mod_cast hmin),Real.log_le_log
      (by exact_mod_cast (show 0<n.minFac by omega)) (by exact_mod_cast Nat.minFac_le (by omega : 0<n))⟩
  · rw [if_neg H]
    exact ⟨le_rfl,Real.log_nonneg (by exact_mod_cast hn.le)⟩

#print axioms pratt_label_cramer_bound
end
end Pratt
