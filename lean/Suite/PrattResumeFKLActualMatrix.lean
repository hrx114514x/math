import Suite.PrattResumeFKLEulerRow
import Suite.PrattResumeFKLMatrixWalk

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def prattFKLMatrix (P : Finset ℕ) (S : Finset ℕ) (s : ℝ)
    (b a : PrattFKLState P) : ℝ := by
  classical
  exact ∑ m∈S.filter (fun m=>prattFKLRowMatch P b a m),(m:ℝ)^(-s)

theorem pratt_fkl_matrix_nonnegative (P S : Finset ℕ) (s : ℝ) (b a : PrattFKLState P) :
    0≤prattFKLMatrix P S s b a := Finset.sum_nonneg (fun _ _=>by positivity)

private theorem pratt_fkl_even_product_bound (D : Finset ℕ) (s : ℝ)
    (hs : 1<s) (hD : ∀ p∈D,p.Prime) (h₂ : 2∈D) :
    (∏ p∈D,((p-1:ℕ):ℝ))* (∏ p∈D,1/((p:ℝ)^s-1)) ≤ 1/((2:ℝ)^s-1) := by
  classical
  have H (p : ℕ) (hp : p∈D) :
      0≤((p-1:ℕ):ℝ)*(1/((p:ℝ)^s-1)) ∧ ((p-1:ℕ):ℝ)*(1/((p:ℝ)^s-1))≤1 := by
    have hp₁ : (1:ℝ)<p := by exact_mod_cast (hD _ hp).one_lt
    have hp₂ : 1<(p:ℝ)^s := Real.one_lt_rpow hp₁ (by linarith)
    have hP : (p:ℝ)≤(p:ℝ)^s := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp₁.le hs.le
    have H : (p:ℝ)-1≤(p:ℝ)^s-1 := sub_le_sub_right hP _
    rw [Nat.cast_sub (hD _ hp).one_lt.le,Nat.cast_one,mul_one_div]
    exact ⟨div_nonneg (sub_nonneg.mpr hp₁.le) (sub_pos.mpr hp₂).le,
      (div_le_one (sub_pos.mpr hp₂)).mpr H⟩
  rw [←Finset.prod_mul_distrib,←Finset.prod_erase_mul _ _ h₂]
  have HE : (∏ p∈D.erase 2, ((p-1:ℕ):ℝ)*(1/((p:ℝ)^s-1)))≤1 :=
    Finset.prod_le_one (fun p hp=>(H p (Finset.mem_of_mem_erase hp)).1)
      (fun p hp=>(H p (Finset.mem_of_mem_erase hp)).2)
  have H2 : 0≤1/((2:ℝ)^s-1) := div_nonneg (by norm_num)
    (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by linarith)))
  norm_num
  simpa only [one_mul,one_div] using mul_le_mul_of_nonneg_right HE H2

/-- All finite FKL predecessor rows obey a strict uniform contraction
    for a fixed cutoff of small primes and a fixed exponent s>1. -/
theorem pratt_fkl_actual_matrix_row (s : ℝ) (hs : 1<s) :
    ∃ y : ℕ,2≤y ∧ ∃ ρ : ℝ,0≤ρ ∧ ρ<1 ∧
      ∀ S : Finset ℕ, (∀ m∈S,2≤m) →
      let P := cutoffPrimes y
      letI : ∀ p : ↥P,Fact p.val.Prime := fun p=>⟨(Finset.mem_filter.mp p.prop).2⟩
      ∀ b : PrattFKLState P, (∑ a : PrattFKLState P,prattFKLMatrix P S s b a)≤ρ := by
  classical
  let ε := ((2:ℝ)^s-2)/2
  have hp : 2<(2:ℝ)^s := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hs
  have hε : 0<ε := by unfold ε; linarith
  obtain ⟨y₀,HY⟩:=pratt_fkl_rough_sum_eventual s ε hs hε
  let y := max 2 y₀
  let P := cutoffPrimes y
  let ρ := (1+ε)/((2:ℝ)^s-1)
  have hρ : 0≤ρ := div_nonneg (by positivity) (by linarith only [hp])
  have hρ₁ : ρ<1 := (div_lt_one (by linarith)).mpr (by unfold ε; linarith only [hp])
  refine ⟨y,le_max_left _ _,ρ,hρ,hρ₁,fun S hS=>?_⟩
  dsimp only
  intro b
  have hP (p : ℕ) (hp : p∈P) : p.Prime := (Finset.mem_filter.mp hp).2
  letI : ∀ p : ↥P,Fact p.val.Prime := fun p=>⟨hP _ p.prop⟩
  let D₀ := prattFKLRowSupport b
  let D := D₀.image Subtype.val
  let T := S.filter (fun m=>(prattFKLRowFiber P hP b m).Nonempty)
  have hDP : D⊆P := by
    intro p hp
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hp
    exact d.prop
  have hD₂ : 2∈D := by
    have H₂ : 2∈P := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)),by decide⟩
    exact Finset.mem_image.mpr ⟨⟨2,H₂⟩,pratt_fkl_two_in_support P hP H₂ b,rfl⟩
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
  have hR : ∑ r∈T.image (prattFKLRoughPart P),(r:ℝ)^(-s)≤1+ε := by
    apply HY y (le_max_right _ _) _
    intro r hr
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hr
    exact pratt_fkl_rough_part_large P m y
      (fun p hp hpy=>Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpy),hp⟩)
  have HT := pratt_fkl_mandatory_support_mass P D T s (1+ε) hs (by positivity) hP hDP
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
    change (∑ a ∈ prattFKLRowFiber P hP b m,(m:ℝ)^(-s))=_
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
  change (∑ a : PrattFKLState P,prattFKLMatrix P S s b a)≤ρ
  rw [HE]
  calc
    _ ≤ ∑ m∈T,(∏ p∈D,((p-1:ℕ):ℝ))*(m:ℝ)^(-s) :=
      Finset.sum_le_sum (fun m _=>mul_le_mul_of_nonneg_right (hDeg m) (by positivity))
    _ = (∏ p∈D,((p-1:ℕ):ℝ))*(∑ m∈T,(m:ℝ)^(-s)) := by rw [Finset.mul_sum]
    _ ≤ (∏ p∈D,((p-1:ℕ):ℝ))*((1+ε)*∏ p∈D,1/((p:ℝ)^s-1)) :=
      mul_le_mul_of_nonneg_left HT (by positivity)
    _ = (1+ε)*((∏ p∈D,((p-1:ℕ):ℝ))*(∏ p∈D,1/((p:ℝ)^s-1))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pratt_fkl_even_product_bound D s hs (fun p hp=>hP p (hDP hp)) hD₂)
      (by positivity)).trans_eq (by unfold ρ; ring)

#print axioms pratt_fkl_actual_matrix_row
end
end Pratt
