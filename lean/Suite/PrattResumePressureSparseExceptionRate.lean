import Suite.PrattResumePressureSparsePowerExceptions

namespace Pratt
open scoped BigOperators
noncomputable section

private theorem pratt_inverse_square_telescopes (Y X : ℕ) (hY : 2≤Y) :
    (∑ s∈Finset.Icc Y X,1/(s:ℝ)^2)≤1/((Y:ℝ)-1) := by
  by_cases hYX : Y≤X
  · let f (s : ℕ) := 1/((s:ℝ)-1)
    have step (s : ℕ) (hs : s∈Finset.Icc Y X) :
        1/(s:ℝ)^2≤f s-f (s+1) := by
      have hs1 : (1:ℝ)<s := by exact_mod_cast hY.trans (Finset.mem_Icc.mp hs).1
      have h0 : 0<(s:ℝ) := by linarith
      have hs0 : 0<(s:ℝ)-1 := by linarith
      have E : f s-f (s+1)=1/(((s:ℝ)-1)*(s:ℝ)) := by
        dsimp [f]
        rw [show (((s+1:ℕ):ℝ)-1)=(s:ℝ) by push_cast; ring]
        field_simp [h0.ne',hs0.ne'] <;> ring
      rw [E]
      apply one_div_le_one_div_of_le (mul_pos hs0 h0)
      nlinarith
    have E : Finset.Icc Y X=Finset.Ico Y (X+1) := by
      ext s
      simp only [Finset.mem_Icc,Finset.mem_Ico]
      omega
    calc
      _≤∑ s∈Finset.Icc Y X,(f s-f (s+1)) := Finset.sum_le_sum step
      _=f Y-f (X+1) := by
        rw [E,Finset.sum_Ico_eq_sub _ (show Y≤X+1 by omega),
          Finset.sum_range_sub',Finset.sum_range_sub']
        ring
      _≤_ := sub_le_self _ (by
        have x0 : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
        dsimp [f]
        rw [show (((X+1:ℕ):ℝ)-1)=(X:ℝ) by push_cast; ring]
        exact (one_div_pos.mpr x0).le)
  · rw [Finset.Icc_eq_empty hYX,Finset.sum_empty]
    have h : (1:ℝ)<Y := by exact_mod_cast hY
    exact one_div_nonneg.mpr (sub_nonneg.mpr h.le)

theorem pratt_sparse_power_tail_bound (Y X k : ℕ) (hY : 2≤Y) (hk : 2≤k) :
    (∑ s∈Finset.Icc Y X,1/(s:ℝ)^k)≤ (2:ℝ)*(1/(Y:ℝ)^(k-1)) := by
  have y : (1:ℝ)<Y := by exact_mod_cast hY
  have y0 : 0<(Y:ℝ) := by linarith
  have yp := pow_pos y0 (k-2)
  have y2 : (2:ℝ)≤Y := by exact_mod_cast hY
  have yr : 1/((Y:ℝ)-1)≤2/(Y:ℝ) := by
    apply (div_le_div_iff₀ (by linarith) y0).mpr
    linarith
  calc
    _≤∑ s∈Finset.Icc Y X, ((Y:ℝ)^(k-2))⁻¹*(1/(s:ℝ)^2) := by
      apply Finset.sum_le_sum
      intro s hs
      have H : (Y:ℝ)≤s := by exact_mod_cast (Finset.mem_Icc.mp hs).1
      have ss := y0.trans_le H
      have eK : k=2+(k-2) := by omega
      have ep : (s:ℝ)^k=(s:ℝ)^2*(s:ℝ)^(k-2) := by rw [←pow_add,←eK]
      rw [ep,one_div,mul_inv,one_div,mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ (pow_pos ss _) yp).mpr (pow_le_pow_left₀ y0.le H _)) (by positivity)
    _ = ((Y:ℝ)^(k-2))⁻¹*(∑ s∈Finset.Icc Y X,1/(s:ℝ)^2) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((Y:ℝ)^(k-2))⁻¹*(2/(Y:ℝ)) :=
      mul_le_mul_of_nonneg_left ((pratt_inverse_square_telescopes Y X hY).trans yr) (by positivity)
    _ = _ := by
      have ee : (Y:ℝ)^(k-1)=(Y:ℝ)^(k-2)*(Y:ℝ) := by
        rw [←pow_succ]
        congr 1
        omega
      rw [ee]
      field_simp

/-- The original unconditioned bad terminal mass is O((1+log X)/Y)
for k=2 and gains every further literal power of Y for k≥3. -/
theorem pratt_sparse_bad_power_mass_at_scale (X Y k : ℕ)
    (hX : 1≤X) (hY : 2≤Y) (hk : 2≤k) :
    (∑ p∈prattSparseBadPowerLabels X Y k,1/(p:ℝ))≤
      (1+Real.log (X:ℝ))*(2*(1/(Y:ℝ)^(k-1))) := by
  have E : (1:ℝ)≤X := by exact_mod_cast hX
  have hL := Real.log_nonneg E
  exact (pratt_sparse_bad_power_reciprocal X Y k hX hY).trans
    (mul_le_mul_of_nonneg_left (pratt_sparse_power_tail_bound Y X k hY hk) (by linarith))

#print axioms pratt_sparse_bad_power_mass_at_scale
end
end Pratt
