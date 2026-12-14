import Suite.PrattResumeCarmichaelExceptionalCount
import Suite.PrattResumeLastException

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2050000

private theorem succ_le_nat_power (q : ℕ) (hq : 2≤q) (k : ℕ) :
    k+1≤q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have H := Nat.mul_le_mul ih hq
    omega

theorem reaches_power_threshold (Y q : ℕ) (hq : 2≤q) :
    ∃ k : ℕ, Y^2≤q^k :=
  ⟨Y^2,(Nat.le_succ _).trans (succ_le_nat_power q hq _)⟩

/-- For high bases keep q², and for low bases just the first power beyond
Y². This covers all original exceptional divisors; it costs no geometric
overcount over higher powers of the same prime. -/
def cutoffPowerSelected (Y q : ℕ) : ℕ := by
  classical
  exact if Y≤q then q^2
    else if h : 2≤q then q^Nat.find (reaches_power_threshold Y q h) else 1

theorem cutoffPowerSelected_pos (Y q : ℕ) (hq : 2≤q) :
    0<cutoffPowerSelected Y q := by
  classical
  unfold cutoffPowerSelected
  split_ifs
  all_goals positivity

theorem cutoffPowerSelected_low (Y q : ℕ) (hq : 2≤q) (hY : q<Y) :
    Y^2≤cutoffPowerSelected Y q := by
  classical
  simpa [cutoffPowerSelected,not_le_of_gt hY,hq] using (Nat.find_spec (reaches_power_threshold Y q hq))

theorem cutoffPowerBad_selected_dvd (Y X n : ℕ) (hn : 0<n) (hX : n≤X)
    (hb : cutoffPowerBad Y n) :
    ∃ q∈Finset.Icc 2 X,cutoffPowerSelected Y q∣n := by
  classical
  obtain ⟨q,k,hprime,hk,hd,H⟩ := hb
  have hq := hprime.two_le
  have hdQ : q∣n := (dvd_pow_self _ hk.ne').trans hd
  refine ⟨q,Finset.mem_Icc.mpr ⟨hq,(Nat.le_of_dvd hn hdQ).trans hX⟩,?_⟩
  rcases H with ⟨hY,hK⟩|⟨hY,hK⟩
  · simpa [cutoffPowerSelected,hY] using (pow_dvd_pow q hK).trans hd
  · have hh := Nat.find_min' (reaches_power_threshold Y q hq) hK
    simpa [cutoffPowerSelected,not_le_of_gt hY,hq] using (pow_dvd_pow q hh).trans hd

theorem pratt_reciprocal_square_interval (Y X : ℕ) (hY : 2≤Y) :
    (∑ q∈Finset.Icc Y X,1/(q:ℝ)^2)≤1/((Y:ℝ)-1) := by
  classical
  by_cases H : Y≤X+1
  · let f (q : ℕ) : ℝ := 1/((q:ℝ)-1)
    have ht : Finset.Icc Y X=Finset.Ico Y (X+1) := by
      ext q
      simp only [Finset.mem_Icc,Finset.mem_Ico]
      omega
    rw [ht]
    calc
      _ ≤ ∑ q∈Finset.Ico Y (X+1),(f q-f (q+1)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq' : (2:ℝ)≤q := by
          exact_mod_cast hY.trans (Finset.mem_Ico.mp hq).1
        dsimp [f]
        push_cast
        have h1 : 0<(q:ℝ)-1 := by linarith
        have h2 : 0<(q:ℝ) := by linarith
        have he : 1/((q:ℝ)-1)-1/(q:ℝ)=1/(((q:ℝ)-1)*(q:ℝ)) := by
          field_simp
        rw [add_sub_cancel_right,he]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      _ = f Y-f (X+1) := by
        rw [Finset.sum_Ico_eq_sub _ H, Finset.sum_range_sub',Finset.sum_range_sub']
        ring
      _ ≤ _ := by
        dsimp [f]
        have h : 0≤(((X+1:ℕ):ℝ)-1) := by simp
        linarith only [one_div_nonneg.mpr h]
  · have he : Finset.Icc Y X=∅ := by
      ext q
      simp [Finset.mem_Icc]
      omega
    rw [he,Finset.sum_empty]
    have hY' : (2:ℝ)≤Y := by exact_mod_cast hY
    exact one_div_nonneg.mpr (by linarith)

theorem cutoffPowerSelected_reciprocal_sum (Y X : ℕ) (hY : 2≤Y) :
    (∑ q∈Finset.Icc 2 X,1/(cutoffPowerSelected Y q:ℝ))≤
      1/((Y:ℝ)-1)+1/(Y:ℝ) := by
  classical
  let S := (Finset.Icc 2 X).filter (fun q=>Y≤q)
  let T := (Finset.Icc 2 X).filter (fun q=>¬Y≤q)
  have hS : S=Finset.Icc Y X := by
    ext q; simp only [S,Finset.mem_filter,Finset.mem_Icc]; omega
  have hT : T ⊆ Finset.range Y := by
    intro q hq
    exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; omega)
  let w (q : ℕ) := 1/(cutoffPowerSelected Y q:ℝ)
  have hHigh : (∑ q∈S,w q)≤1/((Y:ℝ)-1) := by
    have he (q : ℕ) (hq : q∈S) : w q=1/(q:ℝ)^2 := by
      have hh := (Finset.mem_filter.mp hq).2
      simp [w,cutoffPowerSelected,hh]
    rw [Finset.sum_congr rfl he,hS]
    exact pratt_reciprocal_square_interval Y X hY
  have hLow : (∑ q∈T,w q)≤1/(Y:ℝ) := by
    have hYp : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
    calc
      _ ≤ ∑ _q∈T,1/(Y:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqS,hqY⟩ := Finset.mem_filter.mp hq
        have H := cutoffPowerSelected_low Y q (Finset.mem_Icc.mp hqS).1 (by omega)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast H)
      _ ≤ ∑ _q∈Finset.range Y,1/(Y:ℝ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _=>by positivity)
      _ = _ := by simp; field_simp <;> ring
  have hST : S∪T=Finset.Icc 2 X := by
    ext q; simp only [S,T,Finset.mem_union,Finset.mem_filter]; tauto
  have hd : Disjoint S T := Finset.disjoint_left.mpr (by
    intro q hs ht
    exact (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hs).2)
  change (∑ q∈Finset.Icc 2 X,w q)≤_
  rw [←hST,Finset.sum_union hd]
  exact add_le_add hHigh hLow

#print axioms cutoffPowerSelected_reciprocal_sum
#print axioms cutoffPowerBad_selected_dvd
end
end Pratt
