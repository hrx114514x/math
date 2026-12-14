import Suite.PrattResumeIteratesSeedCompanionKernel

namespace Pratt
open Filter
open scoped Topology
noncomputable section

/-- Uniform eventual room for the literal lower endpoint of P in
the real-cell truncation used for the fixed-depth companion row. -/
theorem pratt_seed_companion_lower_cell_room (θ η : ℝ) (hθ : 0<θ) (hη : 0≤η)
    (hGap : 1+η<1/θ) :
    ∀ᶠ q : ℕ in atTop,
      (q:ℝ)^(1+η)≤((⌈(q:ℝ)^(1/θ)⌉₊-1:ℕ):ℝ) ∧
      1≤Real.log (((⌈(q:ℝ)^(1/θ)⌉₊-1:ℕ):ℝ)) := by
  let d := 1/θ-(1+η)
  have hd : 0<d := sub_pos.mpr hGap
  have hNat : Tendsto (fun q : ℕ=>(q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have H := (tendsto_rpow_atTop hd).comp hNat
  have hlog := Real.tendsto_log_atTop.comp hNat
  filter_upwards [H.eventually_ge_atTop (2:ℝ),hlog.eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2:ℕ)] with q hlarge hLo hq
  change 2≤(q:ℝ)^d at hlarge
  change 1≤Real.log (q:ℝ) at hLo
  let X := (q:ℝ)^(1+η)
  let Y := (q:ℝ)^(1/θ)
  let a := ⌈Y⌉₊-1
  have hq1 : (1:ℝ)<q := by exact_mod_cast (show 1<q by omega)
  have hq0 := zero_lt_one.trans hq1
  have hX : (q:ℝ)≤X := by
    dsimp [X]
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hq1.le (show (1:ℝ)≤1+η by linarith))
  have hY : 1<Y := by dsimp [Y]; exact Real.one_lt_rpow hq1 (by positivity)
  have hce : 0<⌈Y⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans hY)
  have ha : ⌈Y⌉₊-1+1=⌈Y⌉₊ := by omega
  have hay : Y≤(a:ℝ)+1 := by
    rw [←Nat.cast_succ]
    change Y≤((⌈Y⌉₊-1+1:ℕ):ℝ)
    rw [ha]
    exact Nat.le_ceil Y
  have hXY : 2*X≤Y := by
    change 2*(q:ℝ)^(1+η)≤(q:ℝ)^(1/θ)
    rw [show 1/θ=d+(1+η) by dsimp [d]; ring,Real.rpow_add hq0 d (1+η)]
    exact mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hq0.le _)
  have hXa : X≤(a:ℝ) := by linarith only [hay,hXY,hX,hq1]
  exact ⟨hXa,hLo.trans (Real.log_le_log hq0 (hX.trans hXa))⟩

/-- The companion finite collection of P endpoint ranges is inside
the exact upper power bound, uniformly on the high-modulus band. -/
theorem pratt_seed_companion_upper_cell_room (P q : ℝ) (b θ R : ℝ) (j : ℕ)
    (hP : 1≤P) (hb : 0<b) (hθ : 0≤θ) (hθ1 : θ≤1) (hR : 1/b≤R)
    (hq : P^b≤q) :
    P^(θ^j)≤q^R := by
  have hp0 : 0<P := zero_lt_one.trans_le hP
  have hR0 : 0≤R := (by positivity : 0≤1/b).trans hR
  have hbR := (div_le_iff₀ hb).mp hR
  have hpow : θ^j≤b*R := (pow_le_one₀ hθ hθ1).trans (by linarith)
  exact (Real.rpow_le_rpow_of_exponent_le hP hpow).trans
    ((Real.rpow_mul hp0.le b R).trans_le
      (Real.rpow_le_rpow (Real.rpow_nonneg hp0.le _) hq hR0))

#print axioms pratt_seed_companion_lower_cell_room
#print axioms pratt_seed_companion_upper_cell_room
end
end Pratt
