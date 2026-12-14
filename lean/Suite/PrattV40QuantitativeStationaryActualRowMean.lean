import Suite.PrattV40QuantitativeStationaryExponentMarginal
import Suite.PrattV40QuantitativeStationaryActualHistoryMean
import Suite.PrattV40QuantitativeHistoryTrace

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_actual_smooth_exponent_fiber (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (b : Pratt.PrattFKLState P) (k : Pratt.prattFKLRowSupport b→ℕ) :
    ENNReal.ofReal (((Pratt.prattFKLRowFiber P hP b (actualSmoothMultiplier b k)).card : ℝ) /
      (actualSmoothMultiplier b k : ℝ)) =
    ∏ p : Pratt.prattFKLRowSupport b,exponentMass (p.val.val:ℝ) (k p) := by
  let D := Pratt.prattFKLRowSupport b
  have h0 (i : D) : (1:ℝ) < i.val.val := by exact_mod_cast (hP i.val.val i.val.property).one_lt
  rw [actual_smooth_predecessor_card P hP b _ (actual_smooth_multiplier_support hP b k)]
  have hprod : (∏ p ∈ D, (p.val-1)) = ∏ p : D, (p.val.val-1) :=
    (Finset.prod_coe_sort D (fun p : P => p.val-1)).symm
  rw [show (∏ p ∈ Pratt.prattFKLRowSupport b, (p.val-1)) = _ from hprod]
  unfold actualSmoothMultiplier exponentMass
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg
    (sub_nonneg.mpr (h0 i).le) (pow_nonneg (by positivity) _))]
  congr 1
  push_cast only [Nat.cast_prod,Nat.cast_pow]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h1 : 1 ≤ i.val.val := (hP i.val.val i.val.property).one_lt.le
  rw [Nat.cast_sub h1, Nat.cast_one,div_eq_mul_inv,inv_pow]

theorem source_exponent_log_ennreal_mean (p : ℝ) (hp : 2≤p) :
    (∑' k : ℕ,exponentMass p k*ENNReal.ofReal (((k:ℝ)+1)*Real.log p)) ≤
      ENNReal.ofReal (2*Real.log p) := by
  have hp1 : 1<p := by linarith
  have hp0 : 0<p := by linarith
  have hlog : 0≤Real.log p := Real.log_nonneg hp1.le
  let f (k : ℕ) := ((k:ℝ)+1)*(p-1)*p⁻¹^(k+1)*Real.log p
  have H := (smooth_prime_exponent_mean p hp1).mul_right (Real.log p)
  have hpSub : 0≤p-1 := by linarith
  have hF (k : ℕ) : 0≤f k := by dsimp [f]; positivity
  have hE (k : ℕ) :
      exponentMass p k*ENNReal.ofReal (((k:ℝ)+1)*Real.log p)=ENNReal.ofReal (f k) := by
    unfold exponentMass
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [f]
    ring
  simp_rw [hE]
  rw [←ENNReal.ofReal_tsum_of_nonneg hF H.summable]
  exact ENNReal.ofReal_le_ofReal (smooth_prime_log_mean_le p hp)

theorem source_log_actual_smooth_multiplier (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (b : Pratt.PrattFKLState P) (k : Pratt.prattFKLRowSupport b→ℕ) :
    Real.log (actualSmoothMultiplier b k:ℝ) =
      ∑ p : Pratt.prattFKLRowSupport b,((k p:ℝ)+1)*Real.log (p.val.val:ℝ) := by
  unfold actualSmoothMultiplier
  rw [Nat.cast_prod,Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
  · intro p _
    exact_mod_cast pow_ne_zero _ (hP p.val.val p.val.property).ne_zero

def sourceSmoothLogD {P : Finset ℕ} (b : Pratt.PrattFKLState P) : ℝ :=
  ∑ p : Pratt.prattFKLRowSupport b,Real.log (p.val.val:ℝ)

theorem source_smoothChoice_log_mean_bound (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (b : Pratt.PrattFKLState P) :
    sourceSmoothChoiceMean hP (fun m=>ENNReal.ofReal (Real.log (m:ℝ))) b ≤
      ENNReal.ofReal (2*sourceSmoothLogD b) := by
  let D := Pratt.prattFKLRowSupport b
  unfold sourceSmoothChoiceMean SmoothChoice
  rw [ENNReal.tsum_sigma']
  have H (k : D→ℕ) :
      (∑' a : Pratt.prattFKLRowFiber P hP b (actualSmoothMultiplier b k),
        smoothChoiceWeight ⟨k,a⟩*ENNReal.ofReal (Real.log (smoothChoiceMultiplier ⟨k,a⟩:ℝ))) =
        (∏ p : D,exponentMass (p.val.val:ℝ) (k p))*
          ENNReal.ofReal (Real.log (actualSmoothMultiplier b k:ℝ)) := by
    rw [tsum_fintype]
    simp only [smoothChoiceWeight,smoothChoiceMultiplier,Finset.sum_const,Finset.card_univ,
      Fintype.card_coe,nsmul_eq_mul]
    rw [←mul_assoc,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),mul_one_div,
      source_actual_smooth_exponent_fiber]
  change (∑' k : D→ℕ,∑' a : Pratt.prattFKLRowFiber P hP b (actualSmoothMultiplier b k),
      smoothChoiceWeight ⟨k,a⟩*ENNReal.ofReal (Real.log (smoothChoiceMultiplier ⟨k,a⟩:ℝ)))≤_
  simp_rw [H,source_log_actual_smooth_multiplier P hP b]
  have hLog (p : D) : 0≤Real.log (p.val.val:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hP p.val.val p.val.property).one_lt.le)
  have HE (k : D→ℕ) :
      ENNReal.ofReal (∑ p : D,((k p:ℝ)+1)*Real.log (p.val.val:ℝ)) =
        ∑ p : D,ENNReal.ofReal (((k p:ℝ)+1)*Real.log (p.val.val:ℝ)) :=
    ENNReal.ofReal_sum_of_nonneg (fun p _=>mul_nonneg (by positivity) (hLog p))
  have HH' (k : D→ℕ) :
      (∏ p : D,exponentMass (p.val.val:ℝ) (k p)) *
        ENNReal.ofReal (∑ p : D,((k p:ℝ)+1)*Real.log (p.val.val:ℝ)) =
      ∑ p : D,(∏ q : D,exponentMass (q.val.val:ℝ) (k q)) *
        ENNReal.ofReal (((k p:ℝ)+1)*Real.log (p.val.val:ℝ)) := by
    rw [HE k, Finset.mul_sum]
  rw [show (∑' k : D→ℕ,(∏ p : D,exponentMass (p.val.val:ℝ) (k p)) *
      ENNReal.ofReal (∑ p : D,((k p:ℝ)+1)*Real.log (p.val.val:ℝ))) =
    ∑' k : D→ℕ,∑ p : D,(∏ q : D,exponentMass (q.val.val:ℝ) (k q)) *
      ENNReal.ofReal (((k p:ℝ)+1)*Real.log (p.val.val:ℝ)) from tsum_congr HH']
  have commute (g : (D → ℕ) → D → ℝ≥0∞) (S : Finset D) :
      (∑' k : D → ℕ, ∑ j ∈ S, g k j) = ∑ j ∈ S, ∑' k : D → ℕ, g k j := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert b W hb ih =>
      simp_rw [Finset.sum_insert hb, ENNReal.tsum_add, ih]
  rw [commute]
  have HH (p : D) :
      (∑' k : D→ℕ, (∏ j : D,exponentMass (j.val.val:ℝ) (k j))*
          ENNReal.ofReal (((k p:ℝ)+1)*Real.log (p.val.val:ℝ))) ≤
       ENNReal.ofReal (2*Real.log (p.val.val:ℝ)) := by
    have hprime (j : D) : (1:ℝ)<j.val.val := by
      exact_mod_cast (hP j.val.val j.val.property).one_lt
    have H := source_exponent_marginal (fun j : D=>(j.val.val:ℝ)) hprime p
      (fun k => ENNReal.ofReal (((k:ℝ)+1)*Real.log (p.val.val:ℝ)))
    exact H.le.trans (source_exponent_log_ennreal_mean _ (by exact_mod_cast (hP p.val.val p.val.property).two_le))
  refine (Finset.sum_le_sum (fun p _=>HH p)).trans_eq ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun p (_:p∈(Finset.univ:Finset D))=>mul_nonneg (by norm_num) (hLog p)),
    sourceSmoothLogD,Finset.mul_sum]

#print axioms source_smoothChoice_log_mean_bound
end
end QuantitativePratt
