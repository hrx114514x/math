import Suite.PrattV14ActualRelaxedMoment
import Suite.PrattV14PrimitiveMomentThreshold

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev ActualPrimitiveFrequencySolution (D : ℕ) (r : ι→ℕ) :=
  {x : ActualFrequencySolution D r // ∀ i,(x.val i).val.Coprime (r i)}

theorem selected_power_absorption (M B : ℝ) (hM : 0≤M) (hB : 1≤B)
    (t k n : ℕ) (hkt : k≤t) (htn : t≤n) :
    (Real.sqrt 6*M/Real.sqrt B)^t*(2*M)^(n-t) ≤ (3*M)^n/(Real.sqrt B)^k := by
  have hS : 1≤Real.sqrt B := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hB)
  have hs : 0<Real.sqrt B := by linarith
  have hA : Real.sqrt 6≤3 := Real.sqrt_le_iff.mpr (by norm_num)
  have hA' : Real.sqrt 6*M≤3*M := mul_le_mul_of_nonneg_right hA hM
  rw [div_pow,div_mul_eq_mul_div]
  calc
    _ ≤ ((3*M)^t*(3*M)^(n-t))/(Real.sqrt B)^t := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hA' _)
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    _ = (3*M)^n/(Real.sqrt B)^t := by rw [← pow_add,Nat.add_sub_cancel' htn]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hS hkt)

/-- Actual, not heuristic, absolute contribution of any primitive
    denominator tuple in the retained main term. The selected-slot
    proof provides at least k gains in 2k slots, and exact frequency
    multiplicity leaves the reciprocal common conductor. -/
theorem actual_primitive_moment_coefficient_bound (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (hCover : ∀ p∈D.primeFactors,∃ i,p∣r i)
    [Fintype (ActualFrequencySolution D r)] (k : ℕ) (hk : 2*k≤Fintype.card ι)
    (S : Finset ℕ) (M : ℕ) (hS : ∀ m∈S,m≤2*M) (hcard : S.card≤2*M)
    (B C₀ : ℝ) (hB1 : 1≤B) (hBM : B≤M) (hR : ∀ i,B^2≤r i)
    (hC : 0≤C₀) (c : ι→ℂ) (hc : ∀ i,‖c i‖≤C₀/(r i:ℝ)) :
    letI : Fintype (ActualPrimitiveFrequencySolution D r) := by
      classical
      infer_instance
    (∑ x : ActualPrimitiveFrequencySolution D r,
      ∏ i,‖c i‖*actualMomentFourier D hD r hr S i (x.val.val i)) ≤
      C₀^(Fintype.card ι)/(D:ℝ) * ((3*(M:ℝ))^(Fintype.card ι)/(Real.sqrt B)^k) := by
  classical
  letI : Fintype (ActualPrimitiveFrequencySolution D r) := by infer_instance
  change (∑ x : ActualPrimitiveFrequencySolution D r,
      ∏ i,‖c i‖*actualMomentFourier D hD r hr S i (x.val.val i)) ≤ _
  let G (x : ActualFrequencySolution D r) :=
    ∏ i,‖c i‖*actualMomentFourier D hD r hr S i (x.val i)
  have hG (x : ActualFrequencySolution D r) : 0≤G x := by
    unfold G
    apply Finset.prod_nonneg
    intro i _
    unfold actualMomentFourier
    positivity
  by_cases H : Nonempty (ActualPrimitiveFrequencySolution D r)
  · obtain ⟨x⟩ := H
    obtain ⟨T,hT,hTd⟩ := actualPrimitiveMoment_threshold_selected D hD r
      (fun i=>(x.val.val i).val) hr x.prop x.val.prop B (by linarith) hR
    have ht : k≤T.card := by omega
    have htn : T.card≤Fintype.card ι := Finset.card_le_univ T
    letI fiberInst : Fintype {x : ActualFrequencySolution D r // ∀ i,(x.val i).val.Coprime (r i)} :=
      inferInstanceAs (Fintype (ActualPrimitiveFrequencySolution D r))
    have HS : (∑ x : ActualPrimitiveFrequencySolution D r,G x.val) ≤
        ∑ x : ActualFrequencySolution D r,G x := by
      have HH := Finset.sum_subtype (F:=fiberInst) (p:=fun x : ActualFrequencySolution D r=>∀ i,(x.val i).val.Coprime (r i))
        (Finset.univ.filter (fun x : ActualFrequencySolution D r=>∀ i,(x.val i).val.Coprime (r i)))
        (fun _=>by simp) G
      rw [← HH]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun y _ _=>hG y)
    refine HS.trans ((actual_relaxed_moment_coefficient_bound D hD r hr hCover T S M hS hcard
      B C₀ hB1 hBM hTd hC c hc).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (selected_power_absorption (M:ℝ) B (by positivity)
      hB1 T.card k (Fintype.card ι) ht htn) (by positivity)
  · letI : IsEmpty (ActualPrimitiveFrequencySolution D r) := not_nonempty_iff.mp H
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    positivity

#print axioms actual_primitive_moment_coefficient_bound
end
end Pratt
