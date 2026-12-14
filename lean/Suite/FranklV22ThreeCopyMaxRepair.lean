import Suite.FranklV10ThreeCopyLift

namespace FranklV22ThreeCopyMaxRepair
open Finset
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

def overlap (p q : A→ℝ) (i : A) := min (p i) (q i)
def loss (p q : A→ℝ) := 1-∑ i,overlap p q i
def excess (p q : A→ℝ) (i : A) := p i-overlap p q i

def maximal (p q : A→ℝ) (i j : A) :=
  (if i=j then overlap p q i else 0) + excess p q i*excess q p j/loss p q

variable (p q : A→ℝ)
theorem loss_symm : loss p q=loss q p := by simp [loss,overlap,min_comm]
theorem overlap_nn (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i) (i : A) :
    0≤overlap p q i := le_min (hp i) (hq i)
theorem excess_nn (i : A) : 0≤excess p q i := sub_nonneg.mpr (min_le_left ..)
theorem excess_sum (hp : ∑ i,p i=1) : ∑ i,excess p q i=loss p q := by
  simp [excess,loss,sum_sub_distrib,hp]
theorem loss_nn (hp : ∑ i,p i=1) : 0≤loss p q := by
  rw [←excess_sum p q hp]
  exact sum_nonneg (fun i _ => excess_nn _ _ i)
theorem maximal_nn (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i) (hm : ∑ i,p i=1)
    (i j : A) : 0≤maximal p q i j := by
  apply add_nonneg
  · split_ifs; exact overlap_nn p q hp hq i; exact le_rfl
  · exact div_nonneg (mul_nonneg (excess_nn _ _ i) (excess_nn _ _ j)) (loss_nn _ _ hm)

theorem maximal_left (hp : ∑ i,p i=1) (hq : ∑ i,q i=1) (i : A) :
    ∑ j,maximal p q i j=p i := by
  unfold maximal
  rw [sum_add_distrib]
  simp only [Finset.sum_ite_eq,mem_univ,if_true]
  have hsum : (∑ j,excess p q i*excess q p j/loss p q) =
      excess p q i*loss p q/loss p q := by
    simp_rw [div_eq_mul_inv]
    rw [←sum_mul,←mul_sum,excess_sum q p hq,←loss_symm p q]
  rw [hsum]
  by_cases hzero : loss p q=0
  · have h := single_le_sum (fun j _ => excess_nn p q j) (mem_univ i)
    rw [excess_sum p q hp,hzero] at h
    have he : excess p q i=0 := le_antisymm h (excess_nn _ _ _)
    simp only [hzero,mul_zero,zero_div,add_zero]
    exact (sub_eq_zero.mp he).symm
  · rw [mul_div_cancel_right₀ _ hzero]
    unfold excess
    ring

theorem maximal_symm (i j : A) : maximal p q i j=maximal q p j i := by
  unfold maximal
  rw [←loss_symm p q,mul_comm (excess q p j) (excess p q i)]
  by_cases h : i=j
  · subst j; simp [overlap,min_comm]
  · simp [h,show j≠i from Ne.symm h]

theorem maximal_right (hp : ∑ i,p i=1) (hq : ∑ i,q i=1) (j : A) :
    ∑ i,maximal p q i j=q j := by
  simp_rw [maximal_symm p q _ j]
  exact maximal_left q p hq hp j

theorem diagonal_exact (i : A) : maximal p q i i=overlap p q i := by
  unfold maximal
  rw [if_pos rfl]
  rcases le_total (p i) (q i) with h|h
  · simp [excess,overlap,min_eq_left h]
  · simp [excess,overlap,min_eq_left h]

/-- The exact disagreement mass of the explicit finite coupling is the
minimum possible disagreement, namely one minus the overlap. -/
theorem disagreement_exact (hp : ∑ i,p i=1) (hq : ∑ i,q i=1) :
    (∑ i,∑ j,if i≠j then maximal p q i j else 0)=loss p q := by
  have hh : (∑ i,∑ j,if i≠j then maximal p q i j else 0)+(∑ i,maximal p q i i)=1 := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ i,∑ j,maximal p q i j := by
        apply sum_congr rfl
        intro i _
        rw [show maximal p q i i=(∑ j,if i=j then maximal p q i j else 0) by simp]
        rw [←sum_add_distrib]
        apply sum_congr rfl
        intro j _
        by_cases h : i=j <;> simp [h]
      _ = 1 := by simp [maximal_left p q hp hq,hp]
  rw [loss]
  simp_rw [diagonal_exact] at hh
  linarith only [hh]

end
end FranklV22ThreeCopyMaxRepair
#print axioms FranklV22ThreeCopyMaxRepair.disagreement_exact
