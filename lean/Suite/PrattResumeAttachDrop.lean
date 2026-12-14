import Suite.PrattResumeActualTV
import Mathlib.Algebra.GeomSum

namespace Pratt
open scoped BigOperators
noncomputable section

/-- The large-first scale drop portion of the attachment argument,
    for actual prime-tested paths. The explicit geometric family of
    first-scale cutoffs makes the finite sum at most 1/128. -/
theorem pratt_attach_scale_drop (τ : ℝ) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (S J : Finset ℕ) (A : ℕ→Finset ℕ) (L : ℕ→ℕ)
    (N q : ℕ) (hq : q.Prime) (hS : ∀ i∈S,i ≤ N)
    (hJ : ∀ j∈J,1 ≤ j) (hA : ∀ j∈J,∀ i∈A j,L j≤ i)
    (hCut : ∀ j∈J,prattScale (L j) ≥
      prattScale N*(128*prattTVConstant 1)^4*((2*prattTVConstant 1)^4)^j) :
    ∑ j∈J,prattIndexedPathMass prattMultiplierIndex Nat.Prime
      (fun m=>τ/(m:ℝ)) (A j) S j q ≤ 1/128 := by
  classical
  let C := prattTVConstant 1
  have hC : 0<C := by
    have H := (pratt_prime_path_rates_explicit τ hτ hτ₂).1
    unfold C prattTVConstant
    exact mul_pos H (div_pos (by norm_num) (sub_pos.mpr prattDescentBase_lt_one))
  have H (j : ℕ) (hj : j∈J) : prattIndexedPathMass prattMultiplierIndex Nat.Prime
      (fun m=>τ/(m:ℝ)) (A j) S j q ≤ ((1:ℝ)/128)*((1:ℝ)/2)^j := by
    let K := (128*C)*((2*C)^j)
    have hK : 0<K := by unfold K; positivity
    have hEq : prattScale N*K^4 = prattScale N*(128*C)^4*((2*C)^4)^j := by
      unfold K
      rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm, mul_assoc]
    have hRat : prattScale N/prattScale (L j) ≤ (1/K)^4 := by
      rw [div_pow,one_pow, div_le_div_iff₀ (prattScale_pos _) (pow_pos hK _),one_mul,hEq]
      exact hCut j hj
    have hFour : (((1/K)^4:ℝ)^(1/4:ℝ))=1/K := by
      rw [← Real.rpow_natCast_mul (by positivity),show ((4:ℕ):ℝ)*(1/4:ℝ)=1 by norm_num,Real.rpow_one]
    have hPow := Real.rpow_le_rpow (div_nonneg (prattScale_pos N).le (prattScale_pos (L j)).le)
      hRat (by norm_num : (0:ℝ)≤1/4)
    rw [hFour] at hPow
    have HP := pratt_prime_TV τ hτ hτ₂ (A j) S (L j) N j q (hA j hj) hS
      (fun e=>by have H := hJ j hj; omega) hq
    calc
      _ ≤ C^(j+1)*(prattScale N/prattScale (L j))^(1/4:ℝ) := HP
      _ ≤ C^(j+1)*(1/K) := mul_le_mul_of_nonneg_left hPow (pow_nonneg hC.le _)
      _ = _ := by
        unfold K
        rw [pow_succ, mul_pow]
        field_simp [hC.ne'] <;> ring
  have hg : ∑ j∈J,((1:ℝ)/2)^j≤1 := by
    by_cases hJ' : J.Nonempty
    · let N' := J.max' hJ'
      let g (i:ℕ) := i+1
      have hSub : J ⊆ (Finset.range N').image g := by
        intro j hj
        have hmax := Finset.le_max' J j hj
        have H := hJ j hj
        exact Finset.mem_image.mpr ⟨j-1,Finset.mem_range.mpr (by unfold N'; omega),by unfold g; omega⟩
      have hg' : ∑ i∈Finset.range N',((1:ℝ)/2)^i≤2 := by
        have H := geom_sum_mul_neg (1/2:ℝ) N'
        norm_num at H
        have hP : 0≤((1:ℝ)/2)^N' := by positivity
        linarith
      calc
        _ ≤ ∑ j∈(Finset.range N').image g,((1:ℝ)/2)^j :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>by positivity)
        _ = (∑ j∈Finset.range N',((1:ℝ)/2)^j)*(1/2:ℝ) := by
          rw [Finset.sum_image (fun a _ b _ h=>by unfold g at h; omega),Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _=>pow_succ _ _)
        _ ≤ _ := by linarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp hJ']
  calc
    _ ≤ ∑ j∈J,((1:ℝ)/128)*((1:ℝ)/2)^j := Finset.sum_le_sum H
    _ = ((1:ℝ)/128)*(∑ j∈J,((1:ℝ)/2)^j) := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith

#print axioms pratt_attach_scale_drop
end
end Pratt
