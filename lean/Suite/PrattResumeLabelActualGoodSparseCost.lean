import Suite.PrattResumeLabelHeightExceptionalTail
import Suite.PrattResumeLabelLargeWeightCutoff

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem pratt_label_actual_good_sparse_cost (C B Z : ℝ) (hC : 1≤C) (hB : 1<B)
    (hZ₁ : Real.exp 1≤Z) (hZ₂ : (16*C*B^2)^2≤Z)
    (p : ℕ) (hp : p.Prime) (hpZ : (p:ℝ)≤Real.exp (Z^B))
    (hT : 1≤Real.log (Real.log ((2^prattLabelDyadIndex p : ℕ):ℝ)))
    (hpE : ¬prattLabelHeightBad C p) (f : ℕ→ℝ)
    (hf : ∀ q : ℕ, (q:ℝ)≤Real.exp Z → f q=0)
    (hF : ∀ q,q.Prime → |f q|≤1) :
    |labelCost f p|≤(C*B+1)*(Real.log Z / Z)*Real.log (p:ℝ) := by
  let X := 2^prattLabelDyadIndex p
  let T := Real.log (Real.log (X:ℝ))
  let Y := ⌈Real.exp Z⌉₊
  have hZ : 0<Z := (Real.exp_pos _).trans_le hZ₁
  have hLogZ : 1≤Real.log Z := by
    simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos _) hZ₁)
  have ⟨hp₁,hp₂⟩ := pratt_label_actual_dyad_index p hp.one_lt
  change X<p at hp₁
  change p≤2*X at hp₂
  have hX : 1<(X:ℝ) := by
    by_contra hh
    have hP : 0<X := by unfold X; positivity
    have HX : X≤1 := by exact_mod_cast (le_of_not_gt hh)
    have HE : X=1 := by omega
    change 1≤Real.log (Real.log (X:ℝ)) at hT
    rw [HE,Nat.cast_one,Real.log_one,Real.log_zero] at hT
    norm_num at hT
  have hTB : T≤B*Real.log Z := by
    have H₁ := Real.log_le_log (show 0<(X:ℝ) by linarith)
      ((by exact_mod_cast hp₁.le : (X:ℝ)≤p).trans hpZ)
    rw [Real.log_exp] at H₁
    have H₂ := Real.log_le_log (Real.log_pos hX) H₁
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
  have hYS : prattSourceCutoff C T≤Y := Nat.ceil_mono (Real.exp_le_exp.mpr hTZ)
  have hM : (cutoffHeight (prattSourceCutoff C T) p:ℝ)≤C*T := by
    apply le_of_not_gt
    intro hBad
    apply hpE
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₁,hp₂⟩,hp,hBad⟩
  have hM' : (cutoffHeight Y p:ℝ)≤C*T := (show
    (cutoffHeight Y p:ℝ)≤cutoffHeight (prattSourceCutoff C T) p by
      exact_mod_cast cutoffHeight_antitone_prime p _ _ hp hYS).trans hM
  have hf' : ∀ q<Y,f q=0 := fun q hq=>hf q ((Nat.lt_ceil).mp hq).le
  have hYSparse : ∀ q, Y≤q → q.Prime → Z≤Real.log (q:ℝ) := by
    intro q hq hq'
    have H : Real.exp Z≤(q:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq : (Y:ℝ)≤q)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) H
  have H := pratt_label_large_weight_actual_cutoff f Y Z hZ hf' hF hYSparse _ p hp le_rfl
  have hNum : (cutoffHeight Y p:ℝ)+1≤(C*B+1)*Real.log Z := by
    have hh := mul_le_mul_of_nonneg_left hTB (show 0≤C by linarith)
    nlinarith only [hh,hLogZ,hM']
  have hL : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  exact H.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by push_cast; exact hNum) hL) hZ.le).trans_eq (by ring))

#print axioms pratt_label_actual_good_sparse_cost
end
end Pratt
