import Suite.PrattResumePressureSparseActualExceptionScale
import Suite.PrattResumePressureDivisorCounting

namespace Pratt
open scoped BigOperators Classical
noncomputable section

def prattSparseInitialBadPower (X Y k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n=>∃ s∈Finset.Icc Y X,s.Prime ∧ s^k∣n)

/-- The source's other exclusion is a prime power dividing the actual
initial integer. A literal zero/one event bounds it by the floor count
for a single progression, with no assumption of event independence. -/
theorem pratt_sparse_initial_power_count (X Y k : ℕ) (hY : 2≤Y) :
    ((prattSparseInitialBadPower X Y k).card:ℝ)≤
      (X:ℝ)*∑ s∈Finset.Icc Y X,1/(s:ℝ)^k := by
  let T := Finset.Icc 1 X
  let R := Finset.Icc Y X
  let f (s n : ℕ) : ℝ := if s^k∣n then 1 else 0
  have f0 (s n : ℕ) : 0≤f s n := by dsimp [f]; split <;> norm_num
  have e1 : ((prattSparseInitialBadPower X Y k).card:ℝ)=
      ∑ n∈T, if ∃ s∈R,s.Prime ∧ s^k∣n then 1 else 0 := by
    simp only [prattSparseInitialBadPower,T,R,Finset.sum_boole]
  rw [e1]
  calc
    _≤∑ n∈T,∑ s∈R,f s n := by
      apply Finset.sum_le_sum
      intro n _
      split
      · rename_i e
        obtain ⟨s,hs,_,hD⟩ := e
        have H := Finset.single_le_sum (f:=fun s=>f s n) (fun s _=>f0 s n) hs
        simpa only [f,if_pos hD] using H
      · exact Finset.sum_nonneg (fun s _=>f0 s n)
    _ = ∑ s∈R,∑ n∈T,f s n := Finset.sum_comm
    _ ≤ ∑ s∈R,(X:ℝ)*(1/(s:ℝ)^k) := by
      apply Finset.sum_le_sum
      intro s hs
      have p : 0<s := by
        have B := (Finset.mem_Icc.mp hs).1
        omega
      have p' : 0<s^k := pow_pos p _
      have E : (∑ n∈T,f s n)=((X/(s^k):ℕ):ℝ) := by
        simp only [T,f,Finset.sum_boole,pratt_card_positive_multiples_eq X _ p']
      rw [E]
      have C : 0<(s:ℝ)^k := by exact_mod_cast p'
      have D : ((X/(s^k):ℕ):ℝ)*(s:ℝ)^k≤(X:ℝ) := by exact_mod_cast Nat.div_mul_le_self X (s^k)
      simpa only [div_eq_mul_inv,one_mul] using (le_div_iff₀ C).mpr D
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem pratt_sparse_initial_square_count (X Y : ℕ) (hY : 2≤Y) :
    ((prattSparseInitialBadPower X Y 2).card:ℝ)≤2*(X:ℝ)/(Y:ℝ) := by
  refine (pratt_sparse_initial_power_count X Y 2 hY).trans ?_
  have H := mul_le_mul_of_nonneg_left (pratt_sparse_power_tail_bound Y X 2 hY (by decide))
    (by positivity : 0≤(X:ℝ))
  have e : (X:ℝ)*(2*(1/(Y:ℝ)^(2-1:ℕ)))=2*(X:ℝ)/(Y:ℝ) := by
    norm_num
    ring
  exact H.trans_eq e

#print axioms pratt_sparse_initial_power_count
#print axioms pratt_sparse_initial_square_count
end
end Pratt
