import Suite.PPTV23UniformPathCoefficients

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem pathCoefficient_remainder_bound (B₀ B₁ : I→I→ℝ) (site : I→ℕ)
    (h₀ : ∀ i j,site i<site j → B₀ i j=0)
    (h₁ : ∀ i j,site i+1<site j → B₁ i j=0)
    (b₀ : ∀ i j,0≤B₀ i j) (b₁ : ∀ i j,0≤B₁ i j)
    (r : ℝ) (rr : 0≤r) (rows : ∀ i,∑ j,(B₀ i j+B₁ i j)≤r)
    (δ : ℝ) (d0 : 0≤δ) (d1 : δ≤1)
    (p k : ℕ) (i j : I) (dist : site i+k=site j) :
    pathMass (fun i j => B₀ i j+δ*B₁ i j) p i j ≤
      δ^k*pathCoefficient B₀ B₁ p k i j+δ^(k+1)*r^p := by
  rw [pathCoefficient_exact_sum]
  let C (d : ℕ) := pathCoefficient B₀ B₁ p d i j
  have Cn (d : ℕ) : 0≤C d := pathCoefficient_nonneg B₀ B₁ p d i j b₀ b₁
  have low (d : ℕ) (h : d<k) : C d=0 :=
    pathCoefficient_large_distance_zero B₀ B₁ site h₀ h₁ p d i j (by omega)
  have Cbound : (∑ d∈Finset.range (p+1),C d)≤r^p := by
    have e := pathCoefficient_exact_sum B₀ B₁ 1 p i j
    rw [show (fun i j => B₀ i j+1*B₁ i j)=(fun i j => B₀ i j+B₁ i j) by funext; simp] at e
    simp only [one_pow,one_mul] at e
    change pathMass (fun i j => B₀ i j+B₁ i j) p i j=∑ d∈Finset.range (p+1),C d at e
    rw [←e]
    exact pathMass_entry_bounded _ r (fun i j => add_nonneg (b₀ i j) (b₁ i j)) rows rr p i j
  by_cases h : k≤p
  · have kn : k∈Finset.range (p+1) := Finset.mem_range.mpr (by omega)
    change (∑ d∈Finset.range (p+1),δ^d*C d)≤_
    rw [←Finset.sum_erase_add _ _ kn]
    have e : (∑ d∈(Finset.range (p+1)).erase k, δ^d*C d) ≤ δ^(k+1)*r^p := by
      calc
        _ ≤ ∑ d∈(Finset.range (p+1)).erase k, δ^(k+1)*C d := by
          apply Finset.sum_le_sum
          intro d hd
          by_cases e : d<k
          · simp [low d e]
          · have de : d≠k := (Finset.mem_erase.mp hd).1
            apply mul_le_mul_of_nonneg_right _ (Cn d)
            exact pow_le_pow_of_le_one d0 d1 (by omega)
        _ = δ^(k+1)*(∑ d∈(Finset.range (p+1)).erase k,C d) := by rw [Finset.mul_sum]
        _ ≤ δ^(k+1)*r^p :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset ..) (fun x _ _ => Cn x)).trans Cbound) (pow_nonneg d0 _)
    exact (add_le_add_right e _).trans_eq (add_comm _ _)
  · have v : (∑ d∈Finset.range (p+1),δ^d*C d)=0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have dn := Finset.mem_range.mp hd
      simp [low d (by omega)]
    change (∑ d∈Finset.range (p+1),δ^d*C d)≤_
    rw [v]
    exact add_nonneg (mul_nonneg (pow_nonneg d0 _) (Cn k)) (mul_nonneg (pow_nonneg d0 _) (pow_nonneg rr _))

#print axioms pathCoefficient_remainder_bound
end
end LeanSuite.PPTSlot
