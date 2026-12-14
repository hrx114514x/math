import Suite.PrattResumeLabelSharpTailAllEps
import Suite.PrattResumeLabelRootModelTailMain

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2300000

/-- The original large-label survival tail has the exact leading
coefficient 1, hence the total limiting label mass is strictly positive.
The fixed-label positivity statement is separate. -/
theorem pratt_labels_large_tail_mass_main (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ,(∀ q,0≤c q) ∧ Summable c ∧ 0<(∑' q,c q) ∧
      (∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      ∃ K : ℝ,0<K ∧ ∀ z : ℝ,3≤z → 1≤Real.log z →
      |(∑' q : ℕ,if z<(q:ℝ) then c q else 0)-1/Real.log z|≤K*(Real.log z)^(-(5/4):ℝ) := by
  obtain ⟨c,hC,hP,hSum,hTc,_,HK⟩:=pratt_labels_sharp_tail_all_eps H
  obtain ⟨K,hK,hKBound⟩:=HK (1/4) (by norm_num)
  let E := 1+3*prattLabelMertensError
  have hE : 0≤E := by unfold E; linarith [pratt_label_mertens_error_nonneg]
  have HMain (z : ℝ) (hz : 3≤z) (hZ : 1≤Real.log z) :
      |(∑' q : ℕ,if z<(q:ℝ) then c q else 0)-1/Real.log z|≤(K+E)*(Real.log z)^(-(5/4):ℝ) := by
    let Z := Real.log z
    let f (q : ℕ) := if z<(q:ℝ) then c q else 0
    let m (q : ℕ) := if z<(q:ℝ) then prattLabelRootModel q else 0
    have hf : Summable f := Summable.of_nonneg_of_le (fun q=>by unfold f; split <;> first | exact hC _ | exact le_rfl)
      (fun q=>by unfold f; split <;> first | exact hC _ | exact le_rfl) hSum
    have hm : Summable m := Summable.of_nonneg_of_le
      (fun q=>by unfold m; split <;> first | exact pratt_label_root_model_nonneg _ | exact le_rfl)
      (fun q=>by unfold m; split <;> first | exact pratt_label_root_model_nonneg _ | exact le_rfl)
      pratt_label_root_model_summable
    have hD (q : ℕ) : |f q-m q|=if z<(q:ℝ) then |c q-prattLabelRootModel q| else 0 := by
      unfold f m
      by_cases h : z<(q:ℝ) <;> simp [h]
    have ⟨hErr,Herr⟩:=hKBound z hz
    have HE : |(∑' q,f q)-(∑' q,m q)|≤K*Z^(-(5/4):ℝ) := by
      rw [←hf.tsum_sub hm]
      have HS : Summable (fun q=>|f q-m q|) := hErr.congr (fun q=> (hD q).symm)
      have HC := norm_tsum_le_tsum_norm (f:=fun q=>f q-m q)
        (by simpa only [Real.norm_eq_abs] using HS)
      simp only [Real.norm_eq_abs,hD] at HC
      exact HC.trans (Herr.trans_eq (by norm_num [Z]))
    have HZ : Real.exp Z=z := Real.exp_log (by linarith)
    have HM := pratt_label_root_model_tail_main Z hZ
    dsimp only at HM
    rw [HZ] at HM
    change |(∑' q,m q)-1/Z|≤E/Z^2 at HM
    have HUpd : E/Z^2≤E*Z^(-(5/4):ℝ) := by
      rw [div_eq_mul_one_div,one_div,←Real.rpow_natCast,←Real.rpow_neg (by linarith : 0≤Z)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)) hE
    change |(∑' q,f q)-1/Z|≤_
    rw [show (∑' q,f q)-1/Z=((∑' q,f q)-(∑' q,m q))+((∑' q,m q)-1/Z) by ring]
    exact (abs_add_le _ _).trans ((add_le_add HE (HM.trans HUpd)).trans_eq (by change _ = (K+E)*Z^(-(5/4):ℝ); ring))
  have hPos : 0<(∑' q,c q) := by
    let Z := max 4 ((2*(K+E))^4)
    let z := Real.exp Z
    have hZ₄ : 4≤Z := le_max_left _ _
    have hZ₀ : 0<Z := by linarith
    have hZ₁ : 1≤Z := by linarith
    have hz₃ : 3≤z := by
      have H := Real.add_one_le_exp Z
      unfold z
      linarith
    have hlg : Real.log z=Z := Real.log_exp Z
    have H := HMain z hz₃ (hlg.symm ▸ hZ₁)
    rw [hlg] at H
    have HR : (2*(K+E))≤Z^(1/4:ℝ) := by
      have hQ : (2*(K+E))^4 ≤ Z := le_max_right _ _
      have HH := Real.rpow_le_rpow (by positivity : 0≤(2*(K+E))^4)
        hQ (by norm_num : 0≤(1/4:ℝ))
      rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤2*(K+E))] at HH
      norm_num at HH
      exact HH
    have HD : (K+E)*Z^(-(5/4):ℝ)≤1/(2*Z) := by
      have Hf : (K+E)/(Z^(1/4:ℝ))≤1/2 := (div_le_iff₀
        (Real.rpow_pos_of_pos hZ₀ _)).mpr (by linarith)
      rw [show (-(5/4):ℝ)=(-(1/4:ℝ))-1 by ring,Real.rpow_sub hZ₀,Real.rpow_one,
        Real.rpow_neg hZ₀.le]
      calc
        (K+E)*((Z^(1/4:ℝ))⁻¹/Z) = ((K+E)/Z^(1/4:ℝ))/Z := by ring
        _ ≤ (1/2)/Z := div_le_div_of_nonneg_right Hf hZ₀.le
        _ = 1/(2*Z) := by ring
    have HT : 0<(∑' q : ℕ,if z<(q:ℝ) then c q else 0) := by
      have H₀ := (abs_le.mp (H.trans HD)).1
      have H₁ : 0<1/(2*Z) := by positivity
      linarith only [H₀,H₁,show 1/Z=2*(1/(2*Z)) by ring]
    have hS : Summable (fun q : ℕ=>if z<(q:ℝ) then c q else 0) :=
      Summable.of_nonneg_of_le (fun q=>by split <;> first | exact hC _ | exact le_rfl)
        (fun q=>by split <;> first | exact hC _ | exact le_rfl) hSum
    exact HT.trans_le (hS.tsum_le_tsum (fun q=>by split <;> first | exact hC _ | exact le_rfl) hSum)
  exact ⟨c,hC,hSum,hPos,hTc,K+E,by positivity,HMain⟩

#print axioms pratt_labels_large_tail_mass_main
end
end Pratt
