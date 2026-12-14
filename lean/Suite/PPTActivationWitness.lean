import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Norm

open scoped BigOperators
namespace PPTActivationWitness

private theorem simple_cauchy {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ S, f i)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, (f i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ : ι => (1:ℝ)) f


/-- A frame-potential bound for the real unit labels in the two-outer-link
construction, proved directly in coordinates (not via spectral assumptions). -/
theorem frame_bound {Q K : Type*} [Fintype Q] [Fintype K]
    (u : Q → K → ℝ) (hu : ∀ q, (∑ k, u q k ^ 2) = 1) :
    (Fintype.card Q : ℝ)^2 ≤ Fintype.card K *
      ∑ q, ∑ r, (∑ k, u q k * u r k)^2 := by
  classical
  have htrace : (∑ k : K, ∑ q : Q, u q k ^ 2) = (Fintype.card Q : ℝ) := by
    rw [Finset.sum_comm]
    simp [hu]
  have hdiag : (∑ k : K, (∑ q : Q, u q k ^ 2)^2) ≤
      ∑ k : K, ∑ l : K, (∑ q : Q, u q k*u q l)^2 := by
    apply Finset.sum_le_sum
    intro k hk
    simp_rw [pow_two]
    exact Finset.single_le_sum (fun l _ => mul_self_nonneg (∑ q, u q k * u q l)) hk
  have hgram : (∑ k : K, ∑ l : K, (∑ q : Q, u q k*u q l)^2) =
      ∑ q : Q, ∑ r : Q, (∑ k : K, u q k * u r k)^2 := by
    conv_lhs =>
      simp only [pow_two, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      enter [2,l]
      rw [Finset.sum_comm]
    conv_rhs =>
      simp only [pow_two, Finset.sum_mul_sum]
    calc
      (∑ l : K, ∑ q : Q, ∑ k : K, ∑ r : Q, (u q k * u q l) * (u r k * u r l))
          = ∑ q : Q, ∑ l : K, ∑ r : Q, ∑ k : K, (u q k * u q l) * (u r k * u r l) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro k _
        ring
  calc
    _ = (∑ k : K, ∑ q : Q, u q k ^ 2)^2 := by rw [htrace]
    _ ≤ (Fintype.card K : ℝ) * ∑ k : K, (∑ q : Q, u q k ^ 2)^2 := by
      simpa using (simple_cauchy Finset.univ (fun k : K => ∑ q : Q, u q k ^ 2))
    _ ≤ _ := by rw [← hgram]; exact mul_le_mul_of_nonneg_left hdiag (by positivity)

/-- Cauchy--Schwarz with the actual nonzero support cardinality, valid for
complex coordinate vectors produced by the label compression. -/
theorem support_bound {Q : Type*} [Fintype Q] (z : Q → ℂ) (S : Finset Q)
    (hS : ∀ q, q ∉ S → z q = 0) :
    ‖∑ q, z q‖^2 ≤ (S.card : ℝ) * ∑ q, ‖z q‖^2 := by
  classical
  have h1 : (∑ q ∈ S, z q) = ∑ q, z q :=
    Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hS q hq)
  have h2 : (∑ q ∈ S, ‖z q‖^2) = ∑ q, ‖z q‖^2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    simp [hS q hq]
  rw [← h1, ← h2]
  have hnorm := norm_sum_le S z
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (simple_cauchy S (fun q => ‖z q‖))

#print axioms frame_bound
#print axioms support_bound
end PPTActivationWitness
