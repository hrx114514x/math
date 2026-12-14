import Suite.PrattResumeFKLActualMatrix

namespace Pratt
open Classical
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 750000 in
/-- Uniform true FKL row bound at a variable exponent and cutoff.
The rough mass may include 1 or may be restricted to nonsmooth steps. -/
theorem source_fkl_variable_row_from_rough (P S : Finset ℕ) (s U : ℝ)
    (hP : ∀ p ∈ P,p.Prime) (h₂ : 2 ∈ P)
    (hs : 1<s) (hU : 0≤U)
    (hS : ∀ m∈S,2≤m)
    [inst : Fintype (PrattFKLState P)] (b : PrattFKLState P)
    (hRU : ∑ r∈S.image (prattFKLRoughPart P),(r:ℝ)^(-s) ≤ U) :
    (∑ a : PrattFKLState P,prattFKLMatrix P S s b a) ≤ U := by
  let D₀ := prattFKLRowSupport b
  let D := D₀.image Subtype.val
  let T := S.filter (fun m=>(prattFKLRowFiber P hP b m).Nonempty)
  have hDP : D⊆P := by
    intro p hp
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hp
    exact d.prop
  have hD₂ : 2∈D :=
    Finset.mem_image.mpr ⟨⟨2,h₂⟩,pratt_fkl_two_in_support P hP h₂ b,rfl⟩
  have hD (m : ℕ) (hm : m∈T) (p : ℕ) (hp : p∈P) : p∈D↔p∣m := by
    obtain ⟨a,ha⟩:=(Finset.mem_filter.mp hm).2
    have H := pratt_fkl_row_support_iff P hP b a m
      ((pratt_fkl_row_fiber_mem P hP b a m).mp ha) ⟨p,hp⟩
    rw [←H]
    constructor
    · intro h
      obtain ⟨p',hp',HE⟩:=Finset.mem_image.mp h
      exact (Subtype.ext HE : p'=⟨p,hp⟩) ▸ hp'
    · exact fun h=>Finset.mem_image.mpr ⟨⟨p,hp⟩,h,rfl⟩
  have hR : ∑ r∈T.image (prattFKLRoughPart P),(r:ℝ)^(-s)≤U := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>by positivity)).trans hRU
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  have HT := pratt_fkl_mandatory_support_mass P D T s U hs hU hP hDP
    (fun m hm=>Nat.zero_lt_of_lt (hS m (Finset.mem_filter.mp hm).1)) hD hR
  have hDeg (m : ℕ) : ((prattFKLRowFiber P hP b m).card:ℝ)≤(∏ p∈D,((p-1:ℕ):ℝ)) := by
    rw [←Nat.cast_prod]
    have H : (∏ p∈D,(p-1))=(∏ p∈D₀,(p.val-1)) := by
      unfold D
      rw [Finset.prod_image (fun p _ q _ H=>Subtype.ext H)]
    exact_mod_cast ((pratt_fkl_predecessor_degree P hP b m).trans_eq H.symm)
  have Hcount (m : ℕ) : (∑ a : PrattFKLState P,if prattFKLRowMatch P b a m then (m:ℝ)^(-s) else 0) =
      ((prattFKLRowFiber P hP b m).card:ℝ)*(m:ℝ)^(-s) := by
    rw [←Finset.sum_filter]
    have he : (Finset.univ.filter (fun a : PrattFKLState P => prattFKLRowMatch P b a m)) =
        prattFKLRowFiber P hP b m := by
      ext a
      simp [pratt_fkl_row_fiber_mem]
    rw [he]
    simp
  have HE : (∑ a : PrattFKLState P,prattFKLMatrix P S s b a) =
      ∑ m∈T,((prattFKLRowFiber P hP b m).card:ℝ)*(m:ℝ)^(-s) := by
    unfold prattFKLMatrix
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [Hcount]
    apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro m hm hmT
    have H : ¬(prattFKLRowFiber P hP b m).Nonempty :=
      fun H=>hmT (Finset.mem_filter.mpr ⟨hm,H⟩)
    simp [Finset.not_nonempty_iff_eq_empty.mp H]
  change (∑ a : PrattFKLState P,prattFKLMatrix P S s b a)≤U
  rw [HE]
  calc
    _ ≤ ∑ m∈T,(∏ p∈D,((p-1:ℕ):ℝ))*(m:ℝ)^(-s) :=
      Finset.sum_le_sum (fun m _=>mul_le_mul_of_nonneg_right (hDeg m) (by positivity))
    _ = (∏ p∈D,((p-1:ℕ):ℝ))*(∑ m∈T,(m:ℝ)^(-s)) := by rw [Finset.mul_sum]
    _ ≤ (∏ p∈D,((p-1:ℕ):ℝ))*(U*∏ p∈D,1/((p:ℝ)^s-1)) :=
      mul_le_mul_of_nonneg_left HT (by positivity)
    _ = U*((∏ p∈D,((p-1:ℕ):ℝ))*(∏ p∈D,1/((p:ℝ)^s-1))) := by ring
    _ ≤ _ := by
      have he : (∏ p∈D,((p-1:ℕ):ℝ))*(∏ p∈D,1/((p:ℝ)^s-1)) ≤ 1 := by
        rw [←Finset.prod_mul_distrib]
        refine Finset.prod_le_one (fun p hp=>?_) (fun p hp=>?_)
        · have hp₁ : (1:ℝ)<p := by exact_mod_cast (hP p (hDP hp)).one_lt
          have hp₂ : 1<(p:ℝ)^s := Real.one_lt_rpow hp₁ (by linarith)
          exact mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr (sub_nonneg.mpr hp₂.le))
        · have hp₁ : (1:ℝ)<p := by exact_mod_cast (hP p (hDP hp)).one_lt
          have hp₂ : 1<(p:ℝ)^s := Real.one_lt_rpow hp₁ (by linarith)
          have hh : (p:ℝ)≤(p:ℝ)^s := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp₁.le hs.le
          rw [Nat.cast_sub (hP p (hDP hp)).one_lt.le,Nat.cast_one,mul_one_div]
          exact (div_le_one (sub_pos.mpr hp₂)).mpr (sub_le_sub_right hh _)
      exact (mul_le_mul_of_nonneg_left he hU).trans_eq (mul_one _)


#print axioms source_fkl_variable_row_from_rough
end
end Pratt
