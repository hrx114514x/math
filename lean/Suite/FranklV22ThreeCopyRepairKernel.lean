import Suite.FranklV22ThreeCopyMaxRepair

namespace FranklV22ThreeCopyRepairKernel
open Finset FranklV22ThreeCopyMaxRepair
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

def kernel (p q : A→ℝ) (i j : A) : ℝ :=
  if p i=0 then q j else maximal p q i j/p i

theorem kernel_nonneg (p q : A→ℝ) (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i)
    (hm : ∑ i,p i=1) (i j : A) : 0≤kernel p q i j := by
  unfold kernel
  split_ifs
  · exact hq j
  · exact div_nonneg (maximal_nn p q hp hq hm i j) (hp i)

theorem kernel_row (p q : A→ℝ) (hp : ∑ i,p i=1) (hq : ∑ i,q i=1) (i : A) :
    ∑ j,kernel p q i j=1 := by
  unfold kernel
  by_cases h : p i=0
  · simp [h,hq]
  · simp only [h,if_false,div_eq_mul_inv,←sum_mul,maximal_left p q hp hq,
      mul_inv_cancel₀ h]

theorem weighted_kernel (p q : A→ℝ) (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i)
    (hm : ∑ i,p i=1) (hqm : ∑ i,q i=1) (i j : A) :
    p i*kernel p q i j=maximal p q i j := by
  unfold kernel
  split_ifs with h
  · rw [h,zero_mul]
    apply le_antisymm (maximal_nn p q hp hq hm i j)
    have hle := single_le_sum (fun k _ => maximal_nn p q hp hq hm i k) (mem_univ j)
    rwa [maximal_left p q hm hqm,h] at hle
  · rw [←mul_div_assoc,mul_comm (p i),mul_div_cancel_right₀ _ h]

theorem transported_repair (p q : A→ℝ) (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i)
    (hm : ∑ i,p i=1) (hqm : ∑ i,q i=1) (j : A) :
    ∑ i,p i*kernel p q i j=q j := by
  simp_rw [weighted_kernel p q hp hq hm hqm]
  exact maximal_right p q hm hqm j

/-- Apply one and the same repair transition to each conditional-i.i.d.
arm, with separate randomness. The new tuple has exactly the product
of the transported conditional marginals. -/
theorem product_transport {J : Type*} [Fintype J] [DecidableEq J]
    (r : A→ℝ) (K : A→A→ℝ) (y : J→A) :
    (∑ x : J→A,(∏ i,r (x i))*(∏ i,K (x i) (y i))) =
    ∏ i,∑ a,r a*K a (y i) := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  exact (prod_mul_distrib (s:=univ)).symm

end
end FranklV22ThreeCopyRepairKernel
#print axioms FranklV22ThreeCopyRepairKernel.transported_repair
#print axioms FranklV22ThreeCopyRepairKernel.product_transport
