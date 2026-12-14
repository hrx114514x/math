import Suite.RankV10MaximalMinorsLocalOrder

open scoped Matrix Polynomial BigOperators
namespace PPTRank
set_option maxHeartbeats 2550000
open Polynomial

/-- If a scalar multiple of a polynomial kernel vector of a linear
pencil has a missing coefficient at degree m, its truncation below m
is also a kernel vector. A nonzero constant term makes that truncation
nonzero. This is the primitive-kernel recurrence argument used to
identify the local leading maximal minors. -/
theorem linear_pencil_kernel_truncation_at_missing_degree
    {I J : Type*} [Fintype J] {m : ℕ} (hm : 0 < m)
    (A : Matrix I J ℂ[X]) (hA : ∀ i j, (A i j).degree ≤ 1)
    (f : J → ℂ[X]) (hf : A *ᵥ f = 0)
    (p : ℂ[X]) (hp : p.coeff 0 ≠ 0) (j₀ : J) (hj₀ : (f j₀).coeff 0 ≠ 0)
    (hmiss : ∀ j, (p * f j).coeff m = 0) :
    ∃ g : J → ℂ[X], g ≠ 0 ∧ A *ᵥ g = 0 ∧ ∀ j, (g j).degree < m := by
  classical
  let z (j : J) := p * f j
  let g (j : J) := z j %ₘ ((X:ℂ[X])^m)
  have hmonic : ((X:ℂ[X])^m).Monic := monic_X.pow _
  have hg (j : J) : (g j).degree < m := by
    have h := degree_modByMonic_lt (z j) hmonic
    rwa [degree_X_pow] at h
  have hdvd (j : J) : (X:ℂ[X])^m ∣ z j - g j := by
    refine ⟨z j /ₘ (X^m),?_⟩
    change z j - (z j %ₘ X^m) = _
    rw [modByMonic_eq_sub_mul_div _ hmonic]
    ring
  have hc (j : J) : (g j).coeff 0 = (z j).coeff 0 := by
    have he := (X_pow_dvd_iff.mp (hdvd j)) 0 hm
    rwa [coeff_sub,sub_eq_zero,eq_comm] at he
  have hnon : g ≠ 0 := by
    intro he
    have hh : (g j₀).coeff 0 ≠ 0 := by
      rw [hc]
      exact (by rw [show z j₀ = p*f j₀ from rfl, mul_coeff_zero]; exact mul_ne_zero hp hj₀)
    exact hh (by rw [he,Pi.zero_apply,coeff_zero])
  have hdvd' (j : J) : (X:ℂ[X])^(m+1) ∣ z j - g j := by
    apply X_pow_dvd_iff.mpr
    intro a ha
    by_cases he : a<m
    · exact (X_pow_dvd_iff.mp (hdvd j)) a he
    · have ha' : a=m := by omega
      subst a
      rw [coeff_sub,hmiss j,(degree_lt_iff_coeff_zero _ _).mp (hg j) m le_rfl,sub_zero]
  have hz : A *ᵥ z = 0 := by
    have hh := congrArg (fun w : I → ℂ[X] => p • w) hf
    change p • (A *ᵥ f) = p • 0 at hh
    rwa [smul_zero,← Matrix.mulVec_smul] at hh
  refine ⟨g,hnon,?_ ,hg⟩
  funext i
  have hsum : (X:ℂ[X])^(m+1) ∣ (A *ᵥ (z-g)) i := by
    unfold Matrix.mulVec dotProduct
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (hdvd' j) _
  have hdiv : (X:ℂ[X])^(m+1) ∣ (A *ᵥ g) i := by
    have hh : A *ᵥ (z-g) = -(A *ᵥ g) := by
      change A.mulVecLin (z-g) = _
      rw [map_sub]
      change A *ᵥ z - A *ᵥ g = _
      rw [hz,zero_sub]
    rwa [hh,Pi.neg_apply,dvd_neg] at hsum
  have hdeg : ((A *ᵥ g) i).degree < m+1 := by
    unfold Matrix.mulVec dotProduct
    apply lt_of_le_of_lt (degree_sum_le _ _)
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe (m+1))).mpr
    intro j _
    have hh := degree_mul_le (A i j) (g j)
    have hl : (g j).degree ≤ ↑(m-1) := by
      by_cases h0 : g j = 0
      · simp [h0]
      · apply Polynomial.degree_le_of_natDegree_le
        have hn := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (hg j)
        omega
    have hle := degree_mul_le_of_le (hA i j) hl
    have hh' : (1:WithBot ℕ) + ↑(m-1) = (m:WithBot ℕ) := by
      exact_mod_cast (show 1+(m-1)=m by omega)
    rw [hh'] at hle
    exact hle.trans_lt (WithBot.coe_lt_coe.mpr (show m < m+1 by omega))
  exact eq_zero_of_dvd_of_degree_lt hdiv (by simpa [degree_X_pow] using hdeg)

#print axioms linear_pencil_kernel_truncation_at_missing_degree
end PPTRank
