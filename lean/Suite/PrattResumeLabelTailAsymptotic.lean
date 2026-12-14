import Suite.PrattResumeLabelLargeTailMassMain
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Pratt
open Filter
open scoped Topology BigOperators Classical
noncomputable section
theorem pratt_label_log_tail_tendsto_of_error (c : ℕ → ℝ) (K : ℝ)
    (hB : ∀ z : ℝ, 3 ≤ z → 1 ≤ Real.log z →
      |(∑' q : ℕ, if z < (q:ℝ) then c q else 0)-1/Real.log z|≤
        K*(Real.log z)^(-(5/4):ℝ)) :
    Tendsto (fun z : ℝ => Real.log z * (∑' q : ℕ, if z < (q : ℝ) then c q else 0))
      atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hM : Tendsto (fun z : ℝ => K*(Real.log z)^(-(1/4):ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4:ℝ))).comp Real.tendsto_log_atTop
    simpa [Function.comp_def] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => K) atTop (𝓝 K)).mul h
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hM
  filter_upwards [eventually_ge_atTop (max 3 (Real.exp 1))] with z hz
  have hz₃ : 3 ≤ z := (le_max_left _ _).trans hz
  have hZ : 1 ≤ Real.log z := by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hz)
  have hZ' : 0 < Real.log z := by linarith
  let S := ∑' q : ℕ, if z < (q:ℝ) then c q else 0
  change ‖Real.log z * S - 1‖ ≤ _
  rw [Real.norm_eq_abs, show Real.log z*S-1=Real.log z*(S-1/Real.log z) by field_simp [hZ'.ne'] <;> ring]
  rw [abs_mul,abs_of_pos hZ']
  exact (mul_le_mul_of_nonneg_left (hB z hz₃ hZ) hZ'.le).trans_eq (by
    let Z := Real.log z
    have hzpow : Z * Z^(-(5/4):ℝ) = Z^(-(1/4):ℝ) := calc
      Z * Z^(-(5/4):ℝ) = Z^(1:ℝ) * Z^(-(5/4):ℝ) := by rw [Real.rpow_one]
      _ = Z^(-(1/4):ℝ) := by rw [← Real.rpow_add hZ']; congr 1 <;> ring
    change Z*(K*Z^(-(5/4):ℝ)) = K*Z^(-(1/4):ℝ)
    rw [mul_left_comm, hzpow])

theorem pratt_labels_tail_asymptotic_source (H : PrattLabelsExternalH) :
    ∃ c : ℕ → ℝ, (∀ q, 0 ≤ c q) ∧ Summable c ∧ 0 < (∑' q, c q) ∧
      (∀ q, Tendsto (fun u => prattLabelMass u q) atTop (𝓝 (c q))) ∧
      Tendsto (fun z : ℝ => Real.log z * (∑' q : ℕ, if z < (q : ℝ) then c q else 0))
        atTop (𝓝 1) := by
  obtain ⟨c,hC,hSum,hPos,hTc,K,hK,hB⟩ := pratt_labels_large_tail_mass_main H
  exact ⟨c,hC,hSum,hPos,hTc,pratt_label_log_tail_tendsto_of_error c K hB⟩

#print axioms pratt_labels_tail_asymptotic_source
end
end Pratt
