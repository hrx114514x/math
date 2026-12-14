import Suite.PrattResumePressureCriticalSuffixTransfer
import Suite.PrattResumePressureCriticalURho

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1900000

def prattCriticalBoundedContinuedSet (P : Finset ℕ)
    (W : ℕ→ℕ→Finset (List ℕ)) (k : ℕ) : Finset ℕ :=
  (Finset.range (k+1)).biUnion (fun j=>prattCriticalActualContinuedSet P (W j))

/-- The original deterministic short-variation payment with an
unknown remaining suffix length up through k. Dyadic candidate
endpoints are deduplicated again at the terminal. -/
theorem pratt_critical_bounded_suffix_mass_transfer :
    ∃ C : ℝ, 1≤C ∧ ∀ (P : Finset ℕ) (W : ℕ→ℕ→Finset (List ℕ)) (k : ℕ) (V : ℝ),
      Real.log 2≤V → (∀ q∈P,q.Prime ∧ 2<q) →
      (∀ j≤k,∀ q∈P,∀ w∈W j q,cutoffPrimeWord 2 q w ∧ w.length=j ∧ ∀ m∈w,Real.log (m:ℝ)≤V) →
      (∑ p∈prattCriticalBoundedContinuedSet P W k,1/(p:ℝ))≤
        ((k+1:ℕ):ℝ)*C^k*(V/Real.log 2)^(1/4:ℝ)*(∑ q∈P,1/(q:ℝ)) := by
  classical
  obtain ⟨C,hC,F⟩ := pratt_critical_actual_suffix_mass_transfer
  refine ⟨C,hC,?_⟩
  intro P W k V hV HP HW
  let D := (V/Real.log 2)^(1/4:ℝ)
  let M := ∑ q∈P,1/(q:ℝ)
  have hD : 0≤D := by
    dsimp [D]
    have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
    exact Real.rpow_nonneg (div_nonneg (hLog.le.trans hV) hLog.le) _
  have hM : 0≤M := Finset.sum_nonneg (fun _ _=>by positivity)
  calc
    _ ≤ ∑ j∈Finset.range (k+1),∑ p∈prattCriticalActualContinuedSet P (W j),1/(p:ℝ) :=
      pratt_biUnion_nonneg_sum _ _ _ (fun _=>by positivity)
    _ ≤ ∑ _j∈Finset.range (k+1), C^k*D*M := by
      apply Finset.sum_le_sum
      intro j hj
      have H : j≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact (F P (W j) j V hV HP (HW j H)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC H) hD) hM)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

/-- One actual dyad of selected segment starts, followed by every
true continuation of allowable length. Exact dependence on Uρ and
the genuine dyadic threshold remains visible. -/
theorem pratt_critical_actual_dyad_and_suffix_mass {ρ : ℝ}
    (U : PrattCriticalGrowingTupleURho ρ) (η : ℝ) (hη : 0<η) (hηρ : η<ρ) :
    ∃ C : ℝ, 1≤C ∧ ∃ Q₀ : ℕ, ∀ Q≥Q₀, 2≤Q → ∀ j : ℕ, 1≤j →
      (j:ℝ)≤(1-η)*Real.log (Q:ℝ)/Real.log (Real.log (Q:ℝ)) →
      ∀ (W : ℕ→ℕ→Finset (List ℕ)) (k : ℕ) (V : ℝ), Real.log 2≤V →
      let P := prattGrowingTerminals Q (prattCriticalGrowingWords Q j)
      (∀ d≤k,∀ q∈P,∀ w∈W d q,cutoffPrimeWord 2 q w ∧ w.length=d ∧ ∀ m∈w,Real.log (m:ℝ)≤V) →
      (∑ p∈prattCriticalBoundedContinuedSet P W k,1/(p:ℝ))≤
        (((k+1:ℕ):ℝ)*C^k*(V/Real.log 2)^(1/4:ℝ))*
          ((Real.log (Q:ℝ))^(-(ρ-η)*(j:ℝ))*(Real.exp 2*Real.log (Q:ℝ)/(j:ℝ))^j) := by
  classical
  obtain ⟨C,hC,F⟩ := pratt_critical_bounded_suffix_mass_transfer
  obtain ⟨Q₀,G⟩ := pratt_critical_actual_dyadic_terminal_mass_opt U η hη hηρ
  refine ⟨C,hC,Q₀,?_⟩
  intro Q hQ0 hQ j hj hjlog W k V hV
  dsimp only
  intro HW
  let P := prattGrowingTerminals Q (prattCriticalGrowingWords Q j)
  have HP : ∀ p∈P,p.Prime ∧ 2<p := by
    intro p hp
    obtain ⟨w,hw,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hQq,hPrime⟩ := Finset.mem_filter.mp hq
    have hqp : (Q+1)≤q := (Finset.mem_Icc.mp hQq).1
    have hM : ∀ m∈w,2≤m := (Finset.mem_filter.mp hw).2.2.1
    have hProd : 1≤w.prod := Nat.one_le_iff_ne_zero.mpr (pratt_word_product_positive w hM).ne'
    have hle := (Nat.le_mul_of_pos_right q (by omega : 0<w.prod)).trans (pratt_prime_word_prod_lower q w)
    exact ⟨by simpa only [List.take_length] using hPrime w.length le_rfl,by omega⟩
  exact (F P W k V hV HP HW).trans (mul_le_mul_of_nonneg_left (G Q hQ0 hQ j hj hjlog)
    (by
      have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
      have hVP : 0≤V := hLog.le.trans hV
      positivity))

#print axioms pratt_critical_bounded_suffix_mass_transfer
#print axioms pratt_critical_actual_dyad_and_suffix_mass
end
end Pratt


