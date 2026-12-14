import Suite.PrattV40QuantitativeShiftedReciprocalTransfer

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

theorem source_finite_exp_tail (c : ℝ) (hc : 0<c) (N a : ℕ) :
    (∑ h∈Finset.Ico a N,Real.exp (-c*(h:ℝ))) ≤ Real.exp (-c*a)/(1-Real.exp (-c)) := by
  let r := Real.exp (-c)
  have hr : 0≤r := by dsimp [r]; positivity
  have hr1 : r<1 := by dsimp [r]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have ho (h : ℕ) : Real.exp (-c*(h:ℝ))=r^h := by
    dsimp [r]
    rw [←Real.exp_nat_mul,mul_comm]
  have H : (Finset.range (N-a)).image (fun i=>a+i)=Finset.Ico a N := by
    ext n
    simp only [Finset.mem_image,Finset.mem_range,Finset.mem_Ico]
    constructor
    · grind
    · rintro ⟨h1,h2⟩
      exact ⟨n-a,by omega,by omega⟩
  simp_rw [ho]
  rw [←H,Finset.sum_image (fun _ _ _ _ h=>Nat.add_left_cancel h)]
  simp_rw [pow_add]
  rw [←Finset.mul_sum]
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  rw [mul_assoc,geom_sum_mul_neg]
  exact mul_le_of_le_one_right (pow_nonneg hr _) (by linarith [pow_nonneg hr (N-a)])

#print axioms source_finite_exp_tail
end
end QuantitativePratt
