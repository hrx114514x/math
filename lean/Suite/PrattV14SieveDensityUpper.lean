import Suite.PrattV14BandDensityRelativeProduct
import Suite.PrattV14SieveConstantTerm

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem truncatedBandDensity_family_norm_upper {I A : Type*} [DecidableEq A]
    (R : Finset I) (S : I→Finset A) (w : A→ℝ) (K : I→ℕ) (b : ℝ)
    (hb : b<1) (hw : ∀ i∈R, ∀ x∈S i,0≤w x ∧ w x≤b) :
    |∏ i∈R,truncatedBandDensity (S i) w (K i)| ≤
      (∏ i∈R,∏ x∈S i,(1-w x)) *
        Real.exp (∑ i∈R,Real.exp (2*(∑ x∈S i,w x)+(∑ x∈S i,w x)/(1-b))/(2:ℝ)^K i) := by
  let d (i : I) := ∏ x∈S i,(1-w x)
  let e (i : I) := Real.exp (2*(∑ x∈S i,w x)+(∑ x∈S i,w x)/(1-b))/(2:ℝ)^K i
  have he (i : I) (hi : i∈R) : |truncatedBandDensity (S i) w (K i)| ≤ d i*Real.exp (e i) := by
    let T := truncatedBandDensity (S i) w (K i)
    have hd : 0<d i := ((Real.exp_pos _).trans_le (bandDensity_exponential_lower _ _ b hb (hw i hi)))
    have HH := truncatedBandDensity_relative_error (S i) w (K i) b hb (hw i hi)
    change |T/d i-1|≤e i at HH
    have Hacc : |T/d i|≤1+e i := by
      have ht := abs_add_le (T/d i-1) (1:ℝ)
      simp only [sub_add_cancel,abs_one] at ht
      linarith
    have HH2 : |T/d i|≤Real.exp (e i) :=
      Hacc.trans (by simpa [add_comm] using Real.add_one_le_exp (e i))
    rw [abs_div,abs_of_pos hd] at HH2
    exact mul_comm (Real.exp (e i)) (d i) ▸ (div_le_iff₀ hd).mp HH2
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ i∈R,d i*Real.exp (e i) := Finset.prod_le_prod (fun _ _=>abs_nonneg _) he
    _ = _ := by rw [Finset.prod_mul_distrib,Real.exp_sum]

theorem bounded_subsets_density_eq_truncated {A : Type*} [DecidableEq A]
    (S : Finset A) (w : A→ℝ) (K : ℕ) :
    (∑ T∈boundedSieveSubsets S K,(-1:ℝ)^T.card * ∏ p∈T,w p)
    = truncatedBandDensity S w K := by
  classical
  rw [boundedSieveSubsets_biUnion,Finset.sum_biUnion (S.pairwise_disjoint_powersetCard.set_pairwise _)]
  unfold truncatedBandDensity finiteESymm
  have HE (j : ℕ) : 
      (∑ T∈S.powersetCard j,(-1:ℝ)^T.card * ∏ p∈T,w p) =
      (-1:ℝ)^j * ∑ T∈S.powersetCard j,∏ p∈T,w p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [(Finset.mem_powersetCard.mp hT).2]
  simp_rw [HE]
  symm
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  · intro j hj hnot
    have H : S.card<j := by
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      by_contra Hc
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hj'⟩)
    have he : S.powersetCard j=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro U hU
      obtain ⟨Hsub,Hcard⟩ := Finset.mem_powersetCard.mp hU
      exact (not_le_of_gt H) (Hcard ▸ Finset.card_le_card Hsub)
    simp [he]

#print axioms truncatedBandDensity_family_norm_upper
#print axioms bounded_subsets_density_eq_truncated
end
end Pratt
