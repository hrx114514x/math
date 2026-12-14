import Suite.PrattV14ActualConditionedMoment

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_relaxed_moment_bound (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (hCover : ∀ p∈D.primeFactors,∃ i,p∣r i)
    (T : Finset ι) [Fintype (ActualFrequencySolution D r)]
    (S : Finset ℕ) (M : ℕ) (hS : ∀ m∈S,m≤2*M) (hcard : S.card≤2*M)
    (B : ℝ) (hB1 : 1≤B) (hBM : B≤M)
    (hBd : ∀ i∈T,B≤sharedFrequencyModulus r T i) :
    (∑ x : ActualFrequencySolution D r,∏ i,actualMomentFourier D hD r hr S i (x.val i)) ≤
      ((∏ i,(r i:ℝ))/(D:ℝ)) *
        (Real.sqrt 6*(M:ℝ)/Real.sqrt B)^T.card * (2*(M:ℝ))^(Fintype.card ι-T.card) := by
  classical
  let d := chooseOutsideDependent D r T hCover
  let E := actualFrequencyFreeEquiv D hD r hr d
  letI (p : ↥D.primeFactors) : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.prop).ne_zero⟩
  letI : Fintype (ActualFreeFrequency D r d) := by unfold ActualFreeFrequency; infer_instance
  letI (base : ActualFreeFrequency D r d) : Fintype (ActualFrozenFrequency D r T d base) :=
    by unfold ActualFrozenFrequency; infer_instance
  let F (x : ActualFreeFrequency D r d) := ∏ i,actualMomentFourier D hD r hr S i ((E.symm x).val i)
  let A := (Real.sqrt 6*(M:ℝ)/Real.sqrt B)^T.card * (2*(M:ℝ))^(Fintype.card ι-T.card)
  have HU := actualFrozenFiber_average_global D r T d F A (fun base => by
    have H := actual_conditioned_moment_bound D hD r hr T d
      (chooseOutsideDependent_outside D r T hCover) base S M hS hcard B hB1 hBM hBd
    simpa [F,A,mul_assoc] using H)
  have HC : (Fintype.card (ActualFrequencySolution D r):ℝ) = (∏ i,(r i:ℝ))/(D:ℝ) := by
    have H := actual_frequency_count_times_modulus D hD r hr hCover
    change D * Nat.card (ActualFrequencySolution D r) = _ at H
    rw [Nat.card_eq_fintype_card] at H
    apply (eq_div_iff (by exact_mod_cast hD.ne_zero)).mpr
    rw [mul_comm]
    exact_mod_cast H
  have HS : (∑ x : ActualFrequencySolution D r,
      ∏ i,actualMomentFourier D hD r hr S i (x.val i)) =
      ∑ x : ActualFreeFrequency D r d,F x :=
    Fintype.sum_equiv E _ _ (fun x=>by unfold F; rw [Equiv.symm_apply_apply])
  rw [HS]
  rw [← Fintype.card_congr E,HC] at HU
  simpa [A,mul_assoc] using HU

/-- After charging each Fourier coefficient by C₀/r_i, the exact
    multiplicity prod(r_i)/D cancels those divisors and leaves 1/D. -/
theorem actual_relaxed_moment_coefficient_bound (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (hCover : ∀ p∈D.primeFactors,∃ i,p∣r i)
    (T : Finset ι) [Fintype (ActualFrequencySolution D r)]
    (S : Finset ℕ) (M : ℕ) (hS : ∀ m∈S,m≤2*M) (hcard : S.card≤2*M)
    (B C₀ : ℝ) (hB1 : 1≤B) (hBM : B≤M)
    (hBd : ∀ i∈T,B≤sharedFrequencyModulus r T i)
    (hC : 0≤C₀) (c : ι→ℂ) (hc : ∀ i,‖c i‖≤C₀/(r i:ℝ)) :
    (∑ x : ActualFrequencySolution D r,
      ∏ i,‖c i‖*actualMomentFourier D hD r hr S i (x.val i)) ≤
      C₀^(Fintype.card ι)/(D:ℝ) *
        (Real.sqrt 6*(M:ℝ)/Real.sqrt B)^T.card * (2*(M:ℝ))^(Fintype.card ι-T.card) := by
  classical
  simp_rw [Finset.prod_mul_distrib,← Finset.mul_sum]
  have hF (i : ι) (a : ZMod (r i)) : 0≤actualMomentFourier D hD r hr S i a := by
    unfold actualMomentFourier
    exact norm_nonneg _
  have Hcoeff : (∏ i,‖c i‖) ≤ C₀^(Fintype.card ι)/(∏ i,(r i:ℝ)) := by
    calc
      _ ≤ ∏ i,C₀/(r i:ℝ) := Finset.prod_le_prod (fun i _=>norm_nonneg _) (fun i _=>hc i)
      _ = _ := by rw [Finset.prod_div_distrib]; simp
  have hR : (0:ℝ)<∏ i,(r i:ℝ) :=
    Finset.prod_pos (fun i _=>by exact_mod_cast (Nat.pos_of_ne_zero (denom_ne_zero hD (hr i))))
  have hD' : (0:ℝ)<(D:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD.ne_zero
  calc
    _ ≤ (C₀^(Fintype.card ι)/(∏ i,(r i:ℝ))) *
        ((∏ i,(r i:ℝ))/(D:ℝ) * (Real.sqrt 6*(M:ℝ)/Real.sqrt B)^T.card *
          (2*(M:ℝ))^(Fintype.card ι-T.card)) :=
      mul_le_mul Hcoeff (actual_relaxed_moment_bound D hD r hr hCover T S M hS hcard B hB1 hBM hBd)
        (Finset.sum_nonneg (fun x _=>Finset.prod_nonneg (fun i _=>hF i (x.val i)))) (by positivity)
    _ = _ := by field_simp [hR.ne',hD'.ne']; ring

#print axioms actual_relaxed_moment_bound
#print axioms actual_relaxed_moment_coefficient_bound
end
end Pratt
