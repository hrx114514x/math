import Suite.PrattV40QuantitativeMoments
import Suite.PrattV40QuantitativeHit

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

set_option maxHeartbeats 800000 in
/-- Many-group moment theorem with reciprocal weights. Unlike using
n≤p≤2n, the actual sum of reciprocal prime-time weights determines
the universal gap. The bad cross and same-prime budgets are additive. -/
theorem multi_residue_moments_weighted {Ω I : Type*}
    (W T : Finset Ω) (F : Finset I) (ρ : Ω → ℝ) (z : Ω → I → ℝ) (u : I → ℝ)
    (S B : Finset (I × I)) (Smax Bmax : ℝ)
    (hρ : ∀ x ∈ W, 0 ≤ ρ x)
    (hz : ∀ x ∈ W, ∀ i ∈ F, z x i = 0 ∨ z x i = 1)
    (hu : ∀ i ∈ F, 0 ≤ u i)
    (hw : 1/2 ≤ ∑ x ∈ T, ρ x) (hw' : ∑ x ∈ T, ρ x ≤ 1)
    (hs : ∀ i ∈ F,
      |(∑ x ∈ W,ρ x*z x i)-(∑ x ∈ T,ρ x)*u i| ≤ u i/4)
    (hG : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → (i,j) ∉ S → (i,j) ∉ B →
      |(∑ x ∈ W, ρ x*z x i*z x j)-u j*(∑ x ∈ W,ρ x*z x i) -
        u i*(∑ x ∈ W,ρ x*z x j)+(∑ x ∈ T,ρ x)*u i*u j| ≤ u i*u j)
    (hS : (∑ i ∈ F, ∑ j ∈ F, if (i,j) ∈ S then ∑ x ∈ W,ρ x*z x i*z x j else 0) ≤ Smax)
    (hB : (∑ i ∈ F, ∑ j ∈ F, if (i,j) ∈ B then ∑ x ∈ W,ρ x*z x i*z x j else 0) ≤ Bmax) :
    let U := ∑ i ∈ F,u i
    let Z := fun x => ∑ i ∈ F,z x i
    U/4 ≤ (∑ x ∈ W,ρ x*Z x) ∧
      (∑ x ∈ W,ρ x*(Z x)^2) ≤ 5*U/4+3*U^2+Smax+Bmax := by
  intro U Z
  let A := fun i => ∑ x ∈ W,ρ x*z x i
  let C := fun i j => ∑ x ∈ W,ρ x*z x i*z x j
  have hA (i) (hi : i ∈ F) := good_residue_single_bounds (u i) (∑ x ∈ T,ρ x) (A i)
    (hu i hi) hw hw' (hs i hi)
  have hC (i) (hi : i ∈ F) (j) (hj : j ∈ F) : 0 ≤ C i j := by
    apply Finset.sum_nonneg
    intro x hx
    rcases hz x hx i hi with h1 | h1 <;> rcases hz x hx j hj with h2 | h2 <;> simp [h1,h2,hρ x hx]
  have hdiag (i) (hi : i ∈ F) : C i i = A i := by
    apply Finset.sum_congr rfl
    intro x hx
    rcases hz x hx i hi with h | h <;> simp [h]
  obtain ⟨hf,hh⟩ := residue_hit_moments W F ρ z
  constructor
  · change U/4 ≤ ∑ x ∈ W,ρ x*Z x
    rw [show (∑ x ∈ W,ρ x*Z x) = ∑ i ∈ F,A i from hf]
    rw [show U/4 = ∑ i ∈ F,u i/4 by exact Finset.sum_div F u (4:ℝ)]
    exact Finset.sum_le_sum (fun i hi => (hA i hi).1)
  · have hGrid : ∀ i ∈ F, ∀ j ∈ F, C i j ≤
        (if i = j then 5*u i/4 else 0) + 3*u i*u j +
          (if (i,j) ∈ S then C i j else 0) + (if (i,j) ∈ B then C i j else 0) := by
      intro i hi j hj
      have hbase : 0 ≤ 3*u i*u j := mul_nonneg (mul_nonneg (by norm_num) (hu i hi)) (hu j hj)
      have hS0 : 0 ≤ (if (i,j) ∈ S then C i j else 0) := by
        split <;> simp [hC i hi j hj]
      have hB0 : 0 ≤ (if (i,j) ∈ B then C i j else 0) := by
        split <;> simp [hC i hi j hj]
      by_cases he : i = j
      · subst j
        have hb : C i i ≤ 5*u i/4 := (hdiag i hi).le.trans (hA i hi).2
        rw [if_pos rfl]
        linarith
      · rw [if_neg he,zero_add]
        by_cases hS' : (i,j) ∈ S
        · rw [if_pos hS']
          linarith
        · by_cases hB' : (i,j) ∈ B
          · rw [if_pos hB']
            linarith
          · rw [if_neg hS',if_neg hB',add_zero,add_zero]
            exact good_residue_pair_bound (u i) (u j) (∑ x ∈ T,ρ x) (A i) (A j) (C i j)
              (hu i hi) (hu j hj) hw' (hs i hi) (hs j hj) (hG i hi j hj he hS' hB')
    have hd : (∑ i ∈ F, ∑ j ∈ F, if i = j then 5*u i/4 else 0) = 5*U/4 := by
      calc
        _ = ∑ i ∈ F, 5*u i/4 := Finset.sum_congr rfl (fun i hi => by simp [hi,eq_comm])
        _ = _ := by rw [← Finset.sum_div,← Finset.mul_sum]
    have hU2 : (∑ i ∈ F, ∑ j ∈ F, 3*u i*u j) = 3*U^2 := by
      simp_rw [← Finset.mul_sum]
      calc
        _ = (∑ i ∈ F,3*u i)*U := (Finset.sum_mul ..).symm
        _ = _ := by rw [← Finset.mul_sum]; ring
    rw [show (∑ x ∈ W,ρ x*(Z x)^2) = ∑ i ∈ F,∑ j ∈ F,C i j from hh]
    refine (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (hGrid i hi))).trans ?_
    simp only [Finset.sum_add_distrib]
    rw [hd,hU2]
    exact add_le_add (add_le_add_left hS _) hB

#print axioms multi_residue_moments_weighted
end
end QuantitativePratt
