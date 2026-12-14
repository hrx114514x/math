import Suite.PrattResumeLabelCramerModelTwoSided
import Suite.PrattResumeTotientEuler

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem pratt_label_model_weight_eq_totient_ratio (d : ℕ) (hd : 0<d) :
    prattLabelModelWeight d.primeFactors=(d:ℝ)/(d.totient:ℝ) := by
  rw [pratt_totient_ratio_euler d hd]
  apply Finset.prod_congr rfl
  intro p hp
  have H : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  field_simp [show (p:ℝ)-1≠0 by linarith]
  <;> ring

/-- Omitting the large prime factors from d/φ(d) costs at most 24/w
on the original prime/pair support. -/
theorem pratt_label_model_totient_truncation (d : ℕ) (w : ℝ)
    (hd : 0<d) (hw : 2≤w) (hCard : d.primeFactors.card≤2) :
    let B := (prattLabelModelPrimes w).filter (fun p=>p∣d)
    0≤(d:ℝ)/(d.totient:ℝ)-prattLabelModelWeight B ∧
    (d:ℝ)/(d.totient:ℝ)-prattLabelModelWeight B≤24/w := by
  classical
  dsimp only
  let B := (prattLabelModelPrimes w).filter (fun p=>p∣d)
  let L := d.primeFactors.filter (fun p : ℕ=>(p:ℝ)≤w)
  let T := d.primeFactors.filter (fun p : ℕ=>¬(p:ℝ)≤w)
  have hBL : B=L := by
    ext p
    unfold B L prattLabelModelPrimes
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,Finset.mem_range,
      Nat.lt_succ_iff,Nat.le_floor_iff (by linarith : 0≤w),Nat.mem_primeFactors]
    have hd' : d≠0 := hd.ne'
    tauto
  have hsplit : prattLabelModelWeight d.primeFactors =
      prattLabelModelWeight B*prattLabelModelWeight T := by
    rw [hBL]
    unfold prattLabelModelWeight
    exact (Finset.prod_filter_mul_prod_filter_not d.primeFactors (fun p : ℕ=>(p:ℝ)≤w)
      (fun p=>(p:ℝ)/((p:ℝ)-1))).symm
  have HB (p : ℕ) (hp : p∈d.primeFactors) :
      1≤(p:ℝ)/((p:ℝ)-1) ∧ (p:ℝ)/((p:ℝ)-1)≤2 := by
    have H : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have H1 : 0<(p:ℝ)-1 := by linarith
    exact ⟨(le_div_iff₀ H1).mpr (by linarith),(div_le_iff₀ H1).mpr (by linarith)⟩
  have HBnn : 0≤prattLabelModelWeight B := by
    rw [hBL]
    apply Finset.prod_nonneg
    exact fun p hp=>zero_le_one.trans (HB p (Finset.mem_filter.mp hp).1).1
  have HBup : prattLabelModelWeight B≤4 := by
    rw [hBL]
    calc
      _ ≤ ∏ _p∈L,(2:ℝ) := Finset.prod_le_prod
        (fun p hp=>zero_le_one.trans (HB p (Finset.mem_filter.mp hp).1).1)
        (fun p hp=>(HB p (Finset.mem_filter.mp hp).1).2)
      _ = (2:ℝ)^L.card := by simp
      _ ≤ (2:ℝ)^2 := pow_le_pow_right₀ (by norm_num)
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans hCard)
      _ = 4 := by norm_num
  have HTlo : 1≤prattLabelModelWeight T := by
    calc
      _ = ∏ _p∈T,(1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _=>zero_le_one)
        (fun p hp=>(HB p (Finset.mem_filter.mp hp).1).1)
  have hw₀ : 0<w := by linarith
  have HTup : prattLabelModelWeight T≤(1+2/w)^2 := by
    have hQ (p : ℕ) (hp : p∈T) : (p:ℝ)/((p:ℝ)-1)≤1+2/w := by
      have H : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      have HT := lt_of_not_ge (Finset.mem_filter.mp hp).2
      have H1 : 0<(p:ℝ)-1 := by linarith
      have hB : w/2≤(p:ℝ)-1 := by linarith
      calc
        _ = 1+1/((p:ℝ)-1) := by field_simp [H1.ne']
        _ ≤ 1+1/(w/2) := add_le_add_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hB) _
        _ = _ := by ring
    calc
      _ ≤ ∏ _p∈T,(1+2/w) := Finset.prod_le_prod (fun p hp=>
        zero_le_one.trans (HB p (Finset.mem_filter.mp hp).1).1) hQ
      _ = (1+2/w)^T.card := by simp
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (div_nonneg (by norm_num) hw₀.le))
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans hCard)
  have Hdiff : prattLabelModelWeight T-1≤6/w := by
    have H : (2/w)^2≤2/w := by
      have H1 : 2/w≤1 := (div_le_one hw₀).mpr hw
      nlinarith only [mul_le_mul_of_nonneg_left H1 (show 0≤2/w by positivity)]
    calc
      _ ≤ (1+2/w)^2-1 := sub_le_sub_right HTup _
      _ = 4/w + (2/w)^2 := by ring
      _ ≤ _ := (add_le_add_left H _).trans_eq (by ring)
  change 0≤(d:ℝ)/(d.totient:ℝ)-prattLabelModelWeight B ∧ _
  rw [←pratt_label_model_weight_eq_totient_ratio d hd,hsplit,←mul_sub_one]
  exact ⟨mul_nonneg HBnn (sub_nonneg.mpr HTlo),
    (mul_le_mul HBup Hdiff (sub_nonneg.mpr HTlo) (by norm_num)).trans_eq (by ring)⟩

#print axioms pratt_label_model_totient_truncation
end
end Pratt
