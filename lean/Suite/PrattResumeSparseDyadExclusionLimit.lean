import Suite.PrattResumeSparsePropagationIntegerDyad

namespace Pratt
open scoped Topology
open Filter
noncomputable section

def prattSparseDoubleLog (X : ℕ) : ℝ :=
  Real.log (Real.log (((2*X:ℕ):ℝ)))

theorem prattSparseDoubleLog_tendsto : Tendsto prattSparseDoubleLog atTop atTop := by
  have W := ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have H := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp W)
  have E : (Real.log ∘ Real.log ∘ fun x : ℕ => (2:ℝ)*(x:ℝ))=prattSparseDoubleLog := by
    funext x
    simp only [prattSparseDoubleLog,Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  rwa [E] at H

/-- The actual sparse integer dyad's high-square exceptional
proportion tends to zero given the source's cutoff and depth scales. -/
theorem pratt_sparse_square_dyad_exclusion_limit (δ C : ℝ) (hd : 0<δ) (hC : 0≤C)
    (Y H : ℕ→ℕ) (hY : ∀ᶠ X in atTop, 2≤Y X ∧ Real.exp ((prattSparseDoubleLog X)^(1+δ))≤Y X)
    (hH : ∀ᶠ X in atTop, (H X:ℝ)≤C*prattSparseDoubleLog X) :
    Tendsto (fun X : ℕ =>
      ((prattFiniteIntegerDyadHits X (prattSparsePropagatedPowerLabels (2*X) (Y X) 2 (H X))).card:ℝ)/(X:ℝ))
      atTop (𝓝 0) := by
  have A := prattSparseDoubleLog_tendsto.eventually
    (pratt_sparse_propagated_square_integer_dyad δ C hd hC)
  have B : Tendsto (fun t : ℝ => 8*(C+1)*Real.exp (-(t^(1+δ)/2))) atTop (𝓝 0) := by
    have b := (tendsto_rpow_atTop (by linarith : 0<1+δ))
    have b1 : Tendsto (fun t : ℝ=>t^(1+δ)/2) atTop atTop := by
      simpa only [div_eq_mul_inv, mul_comm] using (((tendsto_const_mul_atTop_of_pos
        (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)).mpr b))
    have b2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp b1)
    simpa only [mul_zero,Function.comp_apply] using b2.const_mul (8*(C+1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (B.comp prattSparseDoubleLog_tendsto)
  · exact Eventually.of_forall (fun n=>by positivity)
  · filter_upwards [A,hY,hH,eventually_ge_atTop (1:ℕ)] with X HX HY HH X1
    exact HX X (Y X) (H X) X1 HY.1 rfl HY.2 HH

#print axioms pratt_sparse_square_dyad_exclusion_limit
end
end Pratt
