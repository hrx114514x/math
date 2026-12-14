import Suite.PrattResumePressureSmallLowSeeds
import Suite.PrattResumeCarmichaelSparseHighSection

namespace Pratt
open scoped BigOperators Classical
noncomputable section

theorem pratt_integer_harmonic_log_le (X : ℕ) :
    (∑ j∈Finset.Icc 1 X,1/(j:ℝ))≤1+Real.log (X:ℝ) := by
  have eqRange (n : ℕ) : (∑ r∈Finset.range n,1/((r+1:ℕ):ℝ)) =
      ∑ r∈Finset.Icc 1 n,1/(r:ℝ) := by
    rw [Finset.range_eq_Ico,Finset.sum_Ico_add' (fun i : ℕ=>1/(i:ℝ)) 0 n (c:=1)]
    simp only [Nat.add_one,Nat.Ico_succ_right]
  rw [←eqRange]
  induction X with
  | zero => simp
  | succ N ih =>
    by_cases h : N=0
    · simp [h]
    have hN : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hp : 0<(N:ℝ)+1 := by positivity
    have H := Real.log_le_sub_one_of_pos (div_pos hN hp)
    rw [Real.log_div hN.ne' hp.ne'] at H
    have E : (N:ℝ)/((N:ℝ)+1)-1= -(1/((N:ℝ)+1)) := by field_simp <;> ring
    rw [E] at H
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_add,Nat.cast_one] at ih ⊢
    linarith

def prattSparseShiftedPower (X d : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter (fun p=>p.Prime ∧ d∣p-1)

/-- The arithmetic progression reciprocal bound behind the actual
prime-square and high prime-power exceptions, without using PNT. -/
theorem pratt_sparse_shifted_reciprocal (X d : ℕ) (hX : 1≤X) (hd : 0<d) :
    (∑ p∈prattSparseShiftedPower X d,1/(p:ℝ)) ≤ (1+Real.log (X:ℝ))/(d:ℝ) := by
  let F : ℕ→ℕ := fun m=>d*m+1
  have hInj : Function.Injective F := by
    intro x y e
    apply Nat.eq_of_mul_eq_mul_left hd
    exact Nat.add_right_cancel e
  have hsub : prattSparseShiftedPower X d⊆(Finset.Icc 1 X).image F := by
    intro p hp
    obtain ⟨hI,_,hD⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,hPX⟩ := Finset.mem_Icc.mp hI
    obtain ⟨j,hj⟩ := hD
    have ee : F j=p := by dsimp [F]; omega
    have j0 : 0<j := by
      by_contra! H
      have jZ : j=0 := by omega
      rw [jZ,mul_zero] at hj
      omega
    have E : j≤d*j := by simpa using Nat.mul_le_mul_right j (show 1≤d from hd)
    have jX : j≤X := by omega
    exact Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨j0,jX⟩,ee⟩
  have d0 : 0<(d:ℝ) := by exact_mod_cast hd
  calc
    _≤∑ p∈(Finset.Icc 1 X).image F,1/(p:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>by positivity)
    _ = ∑ j∈Finset.Icc 1 X,1/(F j:ℝ) := Finset.sum_image (hInj.injOn)
    _ ≤ ∑ j∈Finset.Icc 1 X,(d:ℝ)⁻¹*(1/(j:ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have j0 : 0<(j:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      rw [show (d:ℝ)⁻¹*(1/(j:ℝ)) = 1/((d:ℝ)*j) by field_simp]
      apply one_div_le_one_div_of_le (mul_pos d0 j0)
      unfold F
      push_cast
      linarith
    _ = (d:ℝ)⁻¹*(∑ j∈Finset.Icc 1 X,1/(j:ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (pratt_integer_harmonic_log_le X) (by positivity)

def prattSparseBadPowerLabels (X Y k : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter
    (fun p=>p.Prime ∧ ∃ s∈Finset.Icc Y X,s.Prime ∧ s^k∣p-1)

/-- Literal finite union estimate over all possible high prime-power
divisors of p-1. No independence or multiplicities are assumed. -/
theorem pratt_sparse_bad_power_reciprocal (X Y k : ℕ) (hX : 1≤X) (hY : 2≤Y) :
    (∑ p∈prattSparseBadPowerLabels X Y k,1/(p:ℝ))≤
      (1+Real.log (X:ℝ))*∑ s∈Finset.Icc Y X,1/(s:ℝ)^k := by
  let T := Finset.Icc 2 X
  let B := Finset.Icc Y X
  let f (p : ℕ) := 1/(p:ℝ)
  let g (s p : ℕ) := if p.Prime ∧ s^k∣p-1 then f p else 0
  have g0 (s p : ℕ) : 0≤g s p := by dsimp [g]; split <;> positivity
  have H (p : ℕ) : (if p.Prime ∧ ∃ s∈B,s.Prime ∧ s^k∣p-1 then f p else 0)≤∑ s∈B,g s p := by
    split
    · rename_i e
      obtain ⟨hp,s,hs,_,hDiv⟩ := e
      exact (show f p=g s p from (if_pos ⟨hp,hDiv⟩).symm).trans_le
        (Finset.single_le_sum (f:=fun r=>g r p) (fun r _=>g0 r p) hs)
    · exact Finset.sum_nonneg (fun s _=>g0 s p)
  change (∑ p∈T.filter _,f p)≤_
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ p∈T,∑ s∈B,g s p := Finset.sum_le_sum (fun p _=>H p)
    _ = ∑ s∈B,∑ p∈T,g s p := Finset.sum_comm
    _ ≤ ∑ s∈B,(1+Real.log (X:ℝ))*(1/(s:ℝ)^k) := by
      apply Finset.sum_le_sum
      intro s hs
      have s0 : 0<s := by
        have E := (Finset.mem_Icc.mp hs).1
        omega
      have e : ∑ p∈T,g s p= ∑ p∈prattSparseShiftedPower X (s^k),1/(p:ℝ) := by
        simp only [prattSparseShiftedPower,Finset.sum_filter,T,g,f]
      rw [e]
      convert pratt_sparse_shifted_reciprocal X (s^k) hX (pow_pos s0 _) using 1
      push_cast
      ring
    _ = _ := (Finset.mul_sum _ _ _).symm

#print axioms pratt_sparse_shifted_reciprocal
#print axioms pratt_sparse_bad_power_reciprocal
end
end Pratt
