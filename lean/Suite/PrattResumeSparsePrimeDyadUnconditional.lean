import Suite.PrattResumePrimeDyadElementaryLower

namespace Pratt
open Filter
noncomputable section

/-- The actual prime-model exceptional fraction for rare squares now
has no prime-cardinality input: the needed denominator comes from the
elementary binomial lower bound. -/
theorem pratt_sparse_propagated_square_prime_dyad_unconditional (δ C : ℝ)
    (hδ : 0<δ) (hC : 0≤C) :
    ∀ᶠ T : ℝ in atTop, ∀ X Y H : ℕ, 0<X → 2≤Y →
      prattSparseDoubleLog X=T →
      Real.exp (T^(1+δ))≤Y → (H:ℝ)≤C*T →
      ((prattSparsePrimeDyadShiftHits X (prattSparsePropagatedPowerLabels (2*X) Y 2 H)).card:ℝ)/
        ((prattSparsePrimeDyad X).card:ℝ)≤
          8*(C+1)/(Real.log 4/6)*Real.exp (-(T^(1+δ)/4)) := by
  have c0 : 0<Real.log 4/6 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 pratt_prime_dyad_count_elementary
  have HN := (Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop).eventually_ge_atTop (2*(N:ℝ))
  filter_upwards [pratt_sparse_propagated_square_prime_dyad δ C (Real.log 4/6) hδ hC c0,HN]
    with T hP hScale
  intro X Y H hX hY hT hy hh
  have x1 : 1<(((2*X:ℕ):ℝ)) := by exact_mod_cast (by omega : 1<2*X)
  have LT : Real.log (((2*X:ℕ):ℝ))=Real.exp T := by
    rw [←hT,prattSparseDoubleLog,Real.exp_log (Real.log_pos x1)]
  have XT : (((2*X:ℕ):ℝ))=Real.exp (Real.exp T) := by
    rw [←LT,Real.exp_log (by linarith : 0<(((2*X:ℕ):ℝ)))]
  have GE : N≤X := by
    change 2*(N:ℝ)≤Real.exp (Real.exp T) at hScale
    rw [←XT,Nat.cast_mul,Nat.cast_ofNat] at hScale
    exact_mod_cast (by linarith only [hScale] : (N:ℝ)≤(X:ℝ))
  apply hP X Y H hX hY hT hy hh
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hN X GE

#print axioms pratt_sparse_propagated_square_prime_dyad_unconditional
end
end Pratt
