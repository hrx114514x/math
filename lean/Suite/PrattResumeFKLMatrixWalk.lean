import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false
variable {A : Type*} [DecidableEq A] [Fintype A]

/-- Nonnegative walk weights; row-to-column orientation is retained
so the bound applies to a fixed original starting residue column. -/
def fklMatrixWalk (M : A→A→ℝ) : ℕ→A→A→ℝ
  | 0,a,b => if a=b then 1 else 0
  | k+1,a,b => ∑ c,M a c*fklMatrixWalk M k c b

theorem fkl_walk_weight_nonnegative (M : A→A→ℝ) (hM : ∀ a b,0≤M a b) :
    ∀ n a b,0≤fklMatrixWalk M n a b := by
  intro n
  induction n with
  | zero => intro a b; unfold fklMatrixWalk; split <;> norm_num
  | succ n ih =>
    intro a b
    exact Finset.sum_nonneg (fun c _=>mul_nonneg (hM a c) (ih c b))

theorem fkl_row_walk_mass_bound (M : A→A→ℝ) (hM : ∀ a b,0≤M a b)
    (ρ : ℝ) (hρ : 0≤ρ) (hRow : ∀ a,(∑ b,M a b)≤ρ) :
    ∀ n a,(∑ b,fklMatrixWalk M n a b)≤ρ^n := by
  classical
  intro n
  induction n with
  | zero =>
    intro a
    simp [fklMatrixWalk,pow_zero]
  | succ n ih =>
    intro a
    simp only [fklMatrixWalk]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ c,M a c*ρ^n :=
        Finset.sum_le_sum (fun c _=>mul_le_mul_of_nonneg_left (ih c) (hM a c))
      _ ≤ ρ*ρ^n := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hRow a) (pow_nonneg hρ _)
      _ = _ := by ring

theorem fkl_finite_column_walk_mass_bound (M : A→A→ℝ) (hM : ∀ a b,0≤M a b)
    (ρ : ℝ) (hρ : 0≤ρ) (hρ₁ : ρ<1) (hRow : ∀ a,(∑ b,M a b)≤ρ) (a : A) (L : ℕ) :
    (∑ n∈Finset.range L,∑ b,fklMatrixWalk M n b a)≤(Fintype.card A:ℝ)/(1-ρ) := by
  classical
  have hElem (n : ℕ) (b : A) : fklMatrixWalk M n b a≤ρ^n :=
    (Finset.single_le_sum (fun c _=>fkl_walk_weight_nonnegative M hM n b c) (Finset.mem_univ a)).trans
      (fkl_row_walk_mass_bound M hM ρ hρ hRow n b)
  have hGeo (N : ℕ) : (∑ k∈Finset.range N,ρ^k)*(1-ρ)=1-ρ^N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,add_mul,ih,pow_succ]
      ring
  have hG : (∑ k∈Finset.range L,ρ^k)≤1/(1-ρ) := by
    apply (le_div_iff₀ (sub_pos.mpr hρ₁)).mpr
    rw [hGeo]
    exact sub_le_self _ (pow_nonneg hρ _)
  calc
    _ ≤ ∑ n∈Finset.range L,∑ _b : A,ρ^n :=
      Finset.sum_le_sum (fun n _=>Finset.sum_le_sum fun b _=>hElem n b)
    _ = (Fintype.card A:ℝ)*(∑ n∈Finset.range L,ρ^n) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]
    _ ≤ (Fintype.card A:ℝ)*(1/(1-ρ)) := mul_le_mul_of_nonneg_left hG (by positivity)
    _ = _ := by ring

#print axioms fkl_finite_column_walk_mass_bound
end
end Pratt
