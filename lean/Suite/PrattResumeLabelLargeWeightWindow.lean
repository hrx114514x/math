import Suite.PrattResumeLabelLargeWeightDyadic

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- The sparse large label admissible cutoff for every dyad below exp(Z^B)
    on the scale in labels §3, with explicit constants. -/
theorem pratt_label_dyadic_sparse_large_window (B D : ℝ) (hB : 1<B) (hD : 0<D) :
    ∃ C : ℝ, 1≤C ∧ ∀ᶠ x : ℝ in atTop,
      ∃ E : Finset ℕ, (E.card:ℝ)≤(188*(2:ℝ)^D+1)*(x/(Real.log x)^D) ∧
      ∀ p∈Finset.Icc (⌊x⌋₊+1) ⌊2*x⌋₊, p.Prime → p∉E →
      ∀ Z : ℝ, Real.exp 1≤Z → (16*C*B^2)^2≤Z → x≤Real.exp (Z^B) →
      ∀ f : ℕ→ℝ, (∀ q : ℕ, (q:ℝ)<Real.exp Z → f q=0) →
      (∀ q, q.Prime → |f q|≤1) →
      |labelCost f p|≤(C*B+1)*(Real.log Z / Z)*Real.log p := by
  obtain ⟨C,hC,H⟩:=pratt_label_dyadic_sparse_large_weight D hD
  have HT := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (1:ℝ))
  refine ⟨C,hC,?_⟩
  filter_upwards [H,HT,eventually_ge_atTop (2:ℝ)] with x hx hT hx₂
  let T := Real.log (Real.log x)
  obtain ⟨E,hE,h⟩:=hx
  refine ⟨E,hE,?_⟩
  intro p hp hp' hpE Z hZ₁ hZ₂ hxZ f hf hf'
  have hZ : 0<Z := (Real.exp_pos _).trans_le hZ₁
  have hLogZ : 1≤Real.log Z := by
    simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos _) hZ₁)
  have hTB : T≤B*Real.log Z := by
    have H₁ := Real.log_le_log (show 0<x by linarith) hxZ
    rw [Real.log_exp] at H₁
    have H₂ := Real.log_le_log (Real.log_pos (show 1<x by linarith)) H₁
    simpa only [Real.log_rpow hZ] using H₂
  have hT₁ : 1≤T := hT
  have hLogT : Real.log T≤T := (Real.log_le_sub_one_of_pos (by linarith : 0<T)).trans (by linarith)
  have hLogSq : (Real.log Z)^2≤16*Real.sqrt Z := by
    have HM := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hZ (1/4:ℝ))
    rw [Real.log_rpow hZ] at HM
    have HH : Real.log Z≤4*Z^(1/4:ℝ) := by linarith
    have HS := mul_le_mul HH HH (show 0≤Real.log Z by linarith) (by positivity : 0≤4*Z^(1/4:ℝ))
    rw [show 4*Z^(1/4:ℝ)*(4*Z^(1/4:ℝ))=16*Real.sqrt Z by
      rw [Real.sqrt_eq_rpow]
      calc
        _ = 16*(Z^(1/4:ℝ)*Z^(1/4:ℝ)) := by ring
        _ = _ := by rw [←Real.rpow_add hZ]; norm_num] at HS
    simpa only [pow_two] using HS
  have hSq := Real.sqrt_le_sqrt hZ₂
  have hN : 0≤16*C*B^2 := by positivity
  rw [Real.sqrt_sq hN] at hSq
  have hTZ : C*T*Real.log T≤Z := by
    calc
      _ ≤ C*T*T := mul_le_mul_of_nonneg_left hLogT (by positivity)
      _ ≤ C*(B*Real.log Z)^2 := by
        have hmm := mul_le_mul hTB hTB (show 0≤T by linarith)
          (by positivity : 0≤B*Real.log Z)
        nlinarith only [mul_le_mul_of_nonneg_left hmm (show 0≤C by linarith)]
      _ = (C*B^2)*(Real.log Z)^2 := by ring
      _ ≤ (C*B^2)*(16*Real.sqrt Z) := mul_le_mul_of_nonneg_left hLogSq (by positivity)
      _ = (16*C*B^2)*Real.sqrt Z := by ring
      _ ≤ Real.sqrt Z*Real.sqrt Z := mul_le_mul_of_nonneg_right hSq (Real.sqrt_nonneg _)
      _ = Z := Real.mul_self_sqrt hZ.le
  refine (h p hp hp' hpE Z hZ hTZ f hf hf').trans ?_
  have hNum : C*T+1≤(C*B+1)*Real.log Z := by
    have hh := mul_le_mul_of_nonneg_left hTB (show 0≤C by linarith)
    nlinarith only [hh,hLogZ]
  have hL : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
  calc
    _ ≤ ((C*B+1)*Real.log Z)*Real.log p/Z :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNum hL) hZ.le
    _ = _ := by ring

#print axioms pratt_label_dyadic_sparse_large_window
end
end Pratt
