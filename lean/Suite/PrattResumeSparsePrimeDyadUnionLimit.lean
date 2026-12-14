import Suite.PrattResumeSparsePrimeDyadHighPower

namespace Pratt
open Filter
open scoped Topology Classical
noncomputable section

/-- The actual union of the sparse manuscript's two rare seed
families is negligible in the prime sample, simultaneously. All
cutoff and depth parameters can vary with the ambient integer. -/
theorem pratt_sparse_both_rare_families_prime_dyad_limit (δ a τ C : ℝ)
    (hd : 0<δ) (ha : 0<a) (ht : 0<τ) (hC : 0≤C)
    (Y Z k H : ℕ→ℕ)
    (hY : ∀ᶠ X in atTop, 2≤Y X ∧ Real.exp ((prattSparseDoubleLog X)^(1+δ))≤Y X)
    (hZ : ∀ᶠ X in atTop, 2≤Z X ∧ Real.exp (a*prattSparseDoubleLog X)≤Z X)
    (hK : ∀ᶠ X in atTop, 2≤k X ∧ τ*prattSparseDoubleLog X≤k X)
    (hH : ∀ᶠ X in atTop, (H X:ℝ)≤C*prattSparseDoubleLog X) :
    Tendsto (fun X : ℕ=>
      ((prattSparsePrimeDyadShiftHits X (prattSparsePropagatedPowerLabels (2*X) (Y X) 2 (H X)) ∪
          prattSparsePrimeDyadShiftHits X (prattSparsePropagatedPowerLabels (2*X) (Z X) (k X) (H X))).card:ℝ)/
        ((prattSparsePrimeDyad X).card:ℝ)) atTop (𝓝 0) := by
  let M := 8*(C+1)/(Real.log 4/6)
  let f (T : ℝ) := M*Real.exp (-(T^(1+δ)/4))
  let g (T : ℝ) := M*Real.exp (-(a*τ*T^2/8))
  have F : Tendsto f atTop (𝓝 0) := by
    have A := tendsto_rpow_atTop (by linarith : 0<1+δ)
    have A' : Tendsto (fun x : ℝ=>x^(1+δ)/4) atTop atTop := by
      simpa only [div_eq_mul_inv,mul_comm] using A.const_mul_atTop (by norm_num : (0:ℝ)<(4:ℝ)⁻¹)
    have H := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp A')).const_mul M
    simpa only [mul_zero,Function.comp_apply,f] using H
  have G : Tendsto g atTop (𝓝 0) := by
    have H : 0<a*τ/8 := by positivity
    have A : Tendsto (fun x : ℝ=>x^2) atTop atTop := by
      simpa only [←Real.rpow_natCast,Nat.cast_ofNat] using
        (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2))
    have A' : Tendsto (fun x : ℝ=>a*τ*x^2/8) atTop atTop := by
      convert A.const_mul_atTop H using 1
      funext x
      ring
    have R := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp A')).const_mul M
    simpa only [mul_zero,Function.comp_apply,g] using R
  have A := prattSparseDoubleLog_tendsto.eventually
    (pratt_sparse_propagated_square_prime_dyad_unconditional δ C hd hC)
  have B := prattSparseDoubleLog_tendsto.eventually
    (pratt_sparse_propagated_high_power_prime_dyad a τ C ha ht hC)
  have Ar := (F.add G).comp prattSparseDoubleLog_tendsto
  rw [zero_add] at Ar
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Ar
  · exact Eventually.of_forall (fun _=>by positivity)
  · filter_upwards [A,B,hY,hZ,hK,hH,eventually_ge_atTop (1:ℕ)] with X A B YZ ZZ KZ HH X1
    let P := prattSparsePrimeDyadShiftHits X (prattSparsePropagatedPowerLabels (2*X) (Y X) 2 (H X))
    let Q := prattSparsePrimeDyadShiftHits X (prattSparsePropagatedPowerLabels (2*X) (Z X) (k X) (H X))
    let N := ((prattSparsePrimeDyad X).card:ℝ)
    have L := A X (Y X) (H X) X1 YZ.1 rfl YZ.2 HH
    have R := B X (Z X) (k X) (H X) X1 ZZ.1 KZ.1 rfl ZZ.2 KZ.2 HH
    have C' : (((P∪Q).card:ℕ):ℝ)≤(P.card:ℝ)+Q.card := by exact_mod_cast Finset.card_union_le P Q
    change (((P∪Q).card:ℕ):ℝ)/N≤f (prattSparseDoubleLog X)+g (prattSparseDoubleLog X)
    refine (div_le_div_of_nonneg_right C' (by dsimp [N]; positivity)).trans ?_
    rw [add_div]
    exact add_le_add L R

#print axioms pratt_sparse_both_rare_families_prime_dyad_limit
end
end Pratt
