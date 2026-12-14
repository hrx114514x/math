import Suite.PrattResumePressureGrowingReciprocal
import Suite.PrattResumePressureExactHeightWords
import Suite.PrattV40QuantitativeFixedLongUniformPower

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- The original critical.tex U_ρ, without identifying ρ with one. -/
def PrattCriticalGrowingTupleURho (ρ : ℝ) : Prop :=
  ∀ η : ℝ, 0<η → η<ρ → ∃ Q₀ : ℕ, ∀ Q≥Q₀, ∀ w : List ℕ,
    1≤w.length → (w.length:ℝ)≤(1-η)*Real.log (Q:ℝ)/Real.log (Real.log (Q:ℝ)) →
    (∀ m∈w,2≤m) → w.prod≤Q^2 →
    ((prattGrowingPrimeStarts Q w).card:ℝ)≤
      (Q:ℝ)*(Real.log (Q:ℝ))^(-(ρ-η)*(w.length:ℝ))

theorem pratt_critical_U_one_iff : PrattCriticalGrowingTupleURho 1 ↔ PrattGrowingTupleU := Iff.rfl

/-- Literal reciprocal terminal count obtained from growth input U and
the multiplicative Rankin simplex bound. Endpoints are counted once,
and no additional probability/independence assumption is used. -/
theorem pratt_critical_growing_tuple_terminal_rankin {ρ : ℝ} (H : PrattCriticalGrowingTupleURho ρ)
    (η : ℝ) (hη0 : 0<η) (hη1 : η<ρ) :
    ∃ Q₀ : ℕ, ∀ Q≥Q₀, 0<Q → ∀ j : ℕ, 1≤j →
      (j:ℝ)≤(1-η)*Real.log (Q:ℝ)/Real.log (Real.log (Q:ℝ)) →
      ∀ W : Finset (List ℕ), (∀ w∈W,w.length=j ∧ (∀ m∈w,2≤m) ∧ w.prod≤Q^2) →
      ∀ s : ℝ, 0<s →
      (∑ p∈prattGrowingTerminals Q W,1/(p:ℝ))≤
        (Real.log (Q:ℝ))^(-(ρ-η)*(j:ℝ))*((Q^2:ℕ):ℝ)^s*(1/s)^j := by
  classical
  obtain ⟨Q₀,hQ⟩:=H η hη0 hη1
  refine ⟨Q₀,?_⟩
  intro Q hQ0 hQp j hj hL W hW s hs
  let g (p : ℕ) := 1/(p:ℝ)
  let S (w : List ℕ) := prattGrowingPrimeStarts Q w
  let K := (Real.log (Q:ℝ))^(-(ρ-η)*(j:ℝ))
  have hQp' : 0<(Q:ℝ) := by exact_mod_cast hQp
  have Hrow (w : List ℕ) (hw : w∈W) :
      (∑ p∈(S w).image (fun q=>readPrimePath q w),g p)≤K*(1/(w.prod:ℝ)) := by
    obtain ⟨hEq,hP,hMax⟩:=hW w hw
    have hPos : 0<(w.prod:ℝ) := by exact_mod_cast pratt_word_product_positive w hP
    have HC := hQ Q hQ0 w (by omega) (by rwa [hEq]) hP hMax
    rw [hEq] at HC
    calc
      _ ≤ ∑ q∈S w,g (readPrimePath q w) :=
        Finset.sum_image_le_of_nonneg (fun p _=>by dsimp [g]; positivity)
      _ ≤ ∑ _q∈S w,1/((Q:ℝ)*(w.prod:ℝ)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hqQ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have HH : Q*w.prod≤readPrimePath q w :=
          (Nat.mul_le_mul_right _ (by omega : Q≤q)).trans (pratt_prime_word_prod_lower q w)
        exact one_div_le_one_div_of_le (mul_pos hQp' hPos) (by exact_mod_cast HH)
      _ = ((S w).card:ℝ)*(1/((Q:ℝ)*(w.prod:ℝ))) := by simp
      _ ≤ ((Q:ℝ)*K)*(1/((Q:ℝ)*(w.prod:ℝ))) :=
        mul_le_mul_of_nonneg_right HC (by positivity)
      _ = (Q:ℝ)*K/((Q:ℝ)*(w.prod:ℝ)) := by ring
      _ = K/(w.prod:ℝ) := (div_eq_div_iff (mul_ne_zero hQp'.ne' hPos.ne') hPos.ne').mpr (by ring)
      _ = _ := by ring
  calc
    _ ≤ ∑ w∈W,∑ p∈(S w).image (fun q=>readPrimePath q w),g p :=
      pratt_biUnion_nonneg_sum _ _ _ (fun p=>by dsimp [g]; positivity)
    _ ≤ ∑ w∈W,K*(1/(w.prod:ℝ)) := Finset.sum_le_sum Hrow
    _ = K*(∑ w∈W,1/(w.prod:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ K*(((Q^2:ℕ):ℝ)^s*(1/s)^j) :=
      mul_le_mul_of_nonneg_left (pratt_word_harmonic_Rankin (Q^2) j s hs W hW) (by positivity)
    _ = _ := by ring


/-- Literal exhaustive finite source family for the length-j blocks. -/
def prattCriticalGrowingWords (Q j : ℕ) : Finset (List ℕ) := by
  classical
  exact (prattFixedWords (Finset.Icc 2 (Q^2)) j).filter
    (fun w=>w.length=j ∧ (∀ m∈w,2≤m) ∧ w.prod≤Q^2)

theorem pratt_critical_actual_block_mem_dyadic_terminals {Q s r j : ℕ} {w : List ℕ}
    (W : cutoffPrimeWord 2 s w) (hJ : w.length=j) (hr : readPrimePath s w=r)
    (hQ : 2≤Q) (hQs : Q<s) (hsQ : s≤2*Q) (hProd : w.prod≤Q^2) :
    r∈prattGrowingTerminals Q (prattCriticalGrowingWords Q j) := by
  classical
  have hM : ∀ m∈w,2≤m :=
    QuantitativePratt.source_all_positive_prime_word_gt_two s (by omega) w W.1
      (fun i hi=>(W.2 i hi).2)
  have hWord : w∈prattCriticalGrowingWords Q j := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,hJ,hM,hProd⟩
    rw [←hJ]
    exact pratt_fixed_words_mem _ w (fun m hm=>Finset.mem_Icc.mpr
      ⟨hM m hm,(pratt_word_multiplier_le_prod w hM m hm).trans hProd⟩)
  refine Finset.mem_biUnion.mpr ⟨w,hWord,Finset.mem_image.mpr ⟨s,?_,hr⟩⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_Icc.mpr ⟨by omega,hsQ⟩,fun i hi=>(W.2 i hi).2⟩

/-- A real dyadic weighted upper bound on all literal candidate
endpoints from U_ρ and the finite Rankin bound. -/
theorem pratt_critical_actual_dyadic_terminal_mass {ρ : ℝ} (H : PrattCriticalGrowingTupleURho ρ)
    (η : ℝ) (hη0 : 0<η) (hη1 : η<ρ) :
    ∃ Q₀ : ℕ, ∀ Q≥Q₀, 0<Q → ∀ j : ℕ, 1≤j →
      (j:ℝ)≤(1-η)*Real.log (Q:ℝ)/Real.log (Real.log (Q:ℝ)) →
      ∀ s : ℝ, 0<s →
      (∑ p∈prattGrowingTerminals Q (prattCriticalGrowingWords Q j),1/(p:ℝ))≤
        (Real.log (Q:ℝ))^(-(ρ-η)*(j:ℝ))*((Q^2:ℕ):ℝ)^s*(1/s)^j := by
  obtain ⟨Q₀,F⟩:=pratt_critical_growing_tuple_terminal_rankin H η hη0 hη1
  exact ⟨Q₀,fun Q hQ0 hQp j hj hlog=>F Q hQ0 hQp j hj hlog _ (fun w hw=>(Finset.mem_filter.mp hw).2)⟩

/-- The original Rankin choice s=j/log Q gives the genuine
u^{-(ρ-η)j}(exp(2)u/j)^j bound, with literal u=log Q. -/
theorem pratt_critical_actual_dyadic_terminal_mass_opt {ρ : ℝ} (H : PrattCriticalGrowingTupleURho ρ)
    (η : ℝ) (hη0 : 0<η) (hη1 : η<ρ) :
    ∃ Q₀ : ℕ, ∀ Q≥Q₀, 2≤Q → ∀ j : ℕ, 1≤j →
      (j:ℝ)≤(1-η)*Real.log (Q:ℝ)/Real.log (Real.log (Q:ℝ)) →
      (∑ p∈prattGrowingTerminals Q (prattCriticalGrowingWords Q j),1/(p:ℝ))≤
        (Real.log (Q:ℝ))^(-(ρ-η)*(j:ℝ))*(Real.exp 2*Real.log (Q:ℝ)/(j:ℝ))^j := by
  obtain ⟨Q₀,F⟩:=pratt_critical_actual_dyadic_terminal_mass H η hη0 hη1
  refine ⟨Q₀,?_⟩
  intro Q hQ0 hQ j hj hlog
  have hQ' : 1<(Q:ℝ) := by exact_mod_cast (show 1<Q by omega)
  have hL : 0<Real.log (Q:ℝ) := Real.log_pos hQ'
  have hJ : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have E := F Q hQ0 (by omega) j hj hlog ((j:ℝ)/Real.log (Q:ℝ)) (div_pos hJ hL)
  have Hpow : ((Q^2:ℕ):ℝ)^((j:ℝ)/Real.log (Q:ℝ))=(Real.exp 2)^j := by
    rw [Nat.cast_pow,Real.rpow_def_of_pos (by positivity : (0:ℝ)<(Q:ℝ)^2),
      Real.log_pow,←Real.exp_nat_mul]
    congr 1
    field_simp
    <;> ring
  have Hinv : 1/((j:ℝ)/Real.log (Q:ℝ))=Real.log (Q:ℝ)/(j:ℝ) := by field_simp
  rw [Hpow,Hinv,mul_assoc,←mul_pow,←mul_div_assoc] at E
  exact E

#print axioms pratt_critical_actual_dyadic_terminal_mass_opt
#print axioms pratt_critical_actual_block_mem_dyadic_terminals
#print axioms pratt_critical_actual_dyadic_terminal_mass
end
end Pratt
