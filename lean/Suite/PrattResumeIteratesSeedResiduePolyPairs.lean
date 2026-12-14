import Suite.PrattResumeLabelBoundarySmallMultipliers
import Suite.PrattResumeIteratesEarlyPrimeUpperExact
import Suite.PrattResumeIteratesSeedSieveGlobal
import Suite.PrattResumeIteratesSeedSieveScale

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Affine prime-pair rows remain valid uniformly up to X^(1/4),
so all subexponential exp((log X)^α) multiplier cutoffs are allowed. -/
theorem pratt_early_affine_pair_rows_poly_cut :
    ∃ K : ℝ,0<K ∧∀ (X m : ℕ),256≤Real.log (X:ℝ) →
      0<m → (m:ℝ)≤(X:ℝ)^(1/4:ℝ) →
      ((prattLabelAffinePairWindow X m).card:ℝ)≤
        K*(X:ℝ)/(Real.log (X:ℝ))^2*(1/(m.totient:ℝ))+2 := by
  obtain ⟨K,hK,HK⟩ := pratt_labels_prime_pairs_source
  refine ⟨4*K,by positivity,?_⟩
  intro X m hU hm hmL
  let V := Real.log (X:ℝ)
  let R := X/m
  let l := Real.log (R:ℝ)
  have hV : 0<V := by change 256≤V at hU; linarith
  have hX0 : (0:ℝ)<X := by
    by_contra! H
    have H0 : (X:ℝ)=0 := le_antisymm H (by positivity)
    rw [H0,Real.log_zero] at hU
    norm_num at hU
  have hX1 : (1:ℝ)<X := by
    have H := Real.exp_lt_exp.mpr hV
    rwa [Real.exp_zero,Real.exp_log hX0] at H
  have hm0 : (0:ℝ)<m := by exact_mod_cast hm
  have hmT : (0:ℝ)<m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hXdiv : (X:ℝ)^(3/4:ℝ)≤(X:ℝ)/(m:ℝ) := by
    calc
      _ = (X:ℝ)/(X:ℝ)^(1/4:ℝ) := by
        rw [show (3/4:ℝ)=1-1/4 by norm_num,Real.rpow_sub hX0,Real.rpow_one]
      _ ≤ _ := div_le_div_of_nonneg_left hX0.le hm0 hmL
  have hLarge : (8:ℝ)≤(X:ℝ)^(3/4:ℝ) := by
    rw [Real.rpow_def_of_pos hX0]
    change 256≤V at hU
    have H : Real.log 8≤7 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
    rw [←Real.exp_log (by norm_num : (0:ℝ)<8)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hR₃ : 3≤R := (Nat.le_div_iff_mul_le hm).mpr (by
    exact_mod_cast ((show 3≤(8:ℝ) by norm_num).trans (hLarge.trans hXdiv) |>
      (le_div_iff₀ hm0).mp))
  have hNf : (X:ℝ)/(m:ℝ)<(R:ℝ)+1 := by
    apply (div_lt_iff₀ hm0).mpr
    exact_mod_cast (show X<(R+1)*m by
      have H := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self R)
      simpa only [Nat.succ_eq_add_one] using H)
  have hR0 : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have hRLow : (X:ℝ)^(3/4:ℝ)/2≤(R:ℝ) := by
    have H : (1:ℝ)≤R := by exact_mod_cast (show 1≤R by omega)
    linarith only [hXdiv,hNf,H]
  have hLog := Real.log_le_log (by positivity : 0<(X:ℝ)^(3/4:ℝ)/2) hRLow
  rw [Real.log_div (Real.rpow_pos_of_pos hX0 _).ne' (by norm_num),Real.log_rpow hX0] at hLog
  have hL2 : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hV2 : V/2≤l := by
    change 256≤V at hU
    change (3/4:ℝ)*V-Real.log 2≤l at hLog
    linarith only [hU,hLog,hL2]
  have hl : 0<l := (show 0<V/2 by positivity).trans_le hV2
  have H : ((prattLabelAffinePairWindow X m).card:ℝ)≤
        ((prattLabelPrimePairDyad m R).card:ℝ)+2 := by
    exact_mod_cast pratt_label_pair_window_count X m hm
  have hR : (R:ℝ)≤(X:ℝ)/(m:ℝ) := (le_div_iff₀ hm0).mpr (by
    change ((X/m:ℕ):ℝ)*m≤X
    exact_mod_cast Nat.div_mul_le_self X m)
  have hL : (V/2)^2≤l^2 := pow_le_pow_left₀ (by positivity) hV2 2
  have hBound : (R:ℝ)/l^2≤((X:ℝ)/(m:ℝ))/(V/2)^2 :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hL).trans
        (div_le_div_of_nonneg_right hR (sq_nonneg _))
  refine H.trans (add_le_add_right ((HK R m hR₃ hm).trans ?_) _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBound hK.le)
    (div_nonneg hm0.le hmT.le)).trans_eq (by field_simp [hm0.ne',hmT.ne',hV.ne']; ring)

theorem pratt_early_affine_pair_prefix_poly_cut :
    ∃ K : ℝ,0<K ∧∀ (X L : ℕ),256≤Real.log (X:ℝ) →
      0<L → (L:ℝ)≤(X:ℝ)^(1/4:ℝ) →
      (∑ m∈Finset.Icc 1 L,((prattLabelAffinePairWindow X m).card:ℝ))≤
        K*(X:ℝ)/(Real.log (X:ℝ))^2*(1+Real.log (L:ℝ))+2*L := by
  obtain ⟨K,hK,HK⟩:=pratt_early_affine_pair_rows_poly_cut
  refine ⟨K*Real.exp 1,by positivity,?_⟩
  intro X L hU hL hCut
  refine (Finset.sum_le_sum (fun m hm=>HK X m hU (Finset.mem_Icc.mp hm).1
    ((by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m:ℝ)≤L).trans hCut))).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    Nat.card_Icc,show L+1-1=L by omega]
  have HT := pratt_totient_harmonic_upper L hL
  calc
    _ ≤ (K*(X:ℝ)/(Real.log (X:ℝ))^2)*((Real.exp 1)*(1+Real.log (L:ℝ)))+(L:ℝ)*2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left HT (by positivity)) _
    _ = _ := by ring

#print axioms pratt_early_affine_pair_prefix_poly_cut
end
end Pratt
