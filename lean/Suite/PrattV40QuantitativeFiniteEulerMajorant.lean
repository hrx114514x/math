import Suite.PrattResumeShiftedEulerBox

namespace Pratt
open Classical
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 700000 in
/-- Actual finite smooth-number families are bounded by their finite
Euler majorant without postulating any infinite product. -/
theorem source_finite_euler_majorant (T S : Finset ℕ) (hT : ∀ p∈T,p.Prime)
    (ε : ℝ) (he : 0<ε) (hS : ∀ m∈S,0<m ∧ m.primeFactors ⊆ T) :
    (∑ m ∈ S,(m:ℝ)^(-1-ε)) ≤ ∏ p∈T,1/(1-(p:ℝ)^(-1-ε)) := by
  let K := S.sup (fun m => T.sup (fun p => m.factorization p)) + 1
  let f (m : S) (p : T) : Fin K := ⟨m.val.factorization p.val,by
    have h := Finset.le_sup (f := fun p => m.val.factorization p) p.property
    exact Nat.lt_succ_of_le (h.trans (Finset.le_sup
      (f := fun m => T.sup (fun p => m.factorization p)) m.property))⟩
  have hEq (m : S) : pratt_euler_number T (fun p => (f m p).val) = m.val := by
    unfold pratt_euler_number
    change (∏ p : T,p.val^(m.val.factorization p.val)) = m.val
    rw [Finset.prod_coe_sort T (fun p : ℕ => p^(m.val.factorization p))]
    have hP := hS m.val m.property
    calc
      _ = ∏ p ∈ m.val.primeFactors,p^(m.val.factorization p) := by
        apply (Finset.prod_subset hP.2 ?_).symm
        intro p hp hpm
        rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hpm
          (Nat.mem_primeFactors.mpr ⟨hT p hp,h,hP.1.ne'⟩)),pow_zero]
      _ = _ := by
        rw [← Nat.prod_factorization_eq_prod_primeFactors]
        exact Nat.factorization_prod_pow_eq_self hP.1.ne'
  have hInj : Function.Injective f := by
    intro a b h
    have H := congrArg (fun z : T → Fin K => pratt_euler_number T (fun p => (z p).val)) h
    change pratt_euler_number T (fun p => (f a p).val) = pratt_euler_number T (fun p => (f b p).val) at H
    rw [hEq,hEq] at H
    exact Subtype.ext H
  have hW (z : T → Fin K) :
      ((pratt_euler_number T (fun p => (z p).val):ℕ):ℝ)^(-1-ε) =
        ∏ p : T, ((p.val:ℝ)^(-1-ε))^((z p).val) := by
    rw [pratt_euler_number,Nat.cast_prod]
    calc
      _ = ∏ p : T,((p.val^(z p).val:ℕ):ℝ)^(-1-ε) := by
        symm
        apply Real.finset_prod_rpow
        intro p _
        positivity
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p _
        rw [Nat.cast_pow,← Real.rpow_mul_natCast (by positivity),
          ← Real.rpow_natCast_mul (by positivity),mul_comm]
  have hGeom (p : T) : (∑ j : Fin K,((p.val:ℝ)^(-1-ε))^j.val) ≤ 1/(1-(p.val:ℝ)^(-1-ε)) := by
    let v := (p.val:ℝ)^(-1-ε)
    have hp : 1 < (p.val:ℝ) := by exact_mod_cast (hT _ p.property).one_lt
    have hv : 0 ≤ v := by positivity
    have hv' : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => v^j)]
    apply (le_div_iff₀ (sub_pos.mpr hv')).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hv _)
  calc
    _ = ∑ m : S,(m.val:ℝ)^(-1-ε) := (Finset.sum_coe_sort _ _).symm
    _ = ∑ z ∈ (Finset.univ : Finset S).image f,
        ((pratt_euler_number T (fun p => (z p).val):ℕ):ℝ)^(-1-ε) := by
      rw [Finset.sum_image (fun a _ b _ h => hInj h)]
      simp only [hEq]
    _ ≤ ∑ z : T→Fin K,((pratt_euler_number T (fun p => (z p).val):ℕ):ℝ)^(-1-ε) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = ∏ p : T,∑ j : Fin K,((p.val:ℝ)^(-1-ε))^j.val := by
      simp_rw [hW]
      exact (Fintype.prod_sum (fun (p : T) (j : Fin K) => ((p.val:ℝ)^(-1-ε))^j.val)).symm
    _ ≤ ∏ p : T,1/(1-(p.val:ℝ)^(-1-ε)) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun p _ => hGeom p)
    _ = _ := Finset.prod_coe_sort T (fun p : ℕ => 1/(1-(p:ℝ)^(-1-ε)))

#print axioms source_finite_euler_majorant
end
end Pratt
