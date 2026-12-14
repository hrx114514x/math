import Suite.PPTV23SourceCleanMass
import Mathlib.Analysis.SpecificLimits.Normed

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {N : ℕ}
local notation "I" => Fin (N+1)

theorem uniform_short_clean_upper (a : I→I→ℝ) (δ c : ℝ)
    (hd : 0<δ) (hc : 0<c) (small : 2*δ<1)
    (ap : ∀ i j,0≤a i j) (rows : ∀ i,∑ j,a i j≤2*δ/c)
    (zero : ∀ i j,i.val+1<j.val → a i j=0)
    (i j : I) (l : ℕ) (dist : i.val+l=j.val)
    (edge : ∀ k r : I,i.val≤k.val → k.val+1=r.val → r.val≤j.val → a k r=δ/c) :
    unmarkedContinuousMass a c 1 i j ≤
      Real.exp (-c)*(δ^l/(l.factorial:ℝ)+(2*δ)^(l+1)/(1-2*δ)) := by
  let w (s : ℕ) := poissonWeight c s * pathMass a s i j
  have wp s : 0≤w s := mul_nonneg (poissonWeight_nonneg _ hc.le _)
    (resetPathMass_nonneg a (fun _ _ => 0) ap (by simp) s i j).1
  have wb s : w s≤Real.exp (-c)*(2*δ)^s := by
    have m := pathMass_entry_bounded a (2*δ/c) ap rows (by positivity) s i j
    have z := mul_le_mul_of_nonneg_left m (poissonWeight_nonneg _ hc.le s)
    have e : poissonWeight c s*(2*δ/c)^s=Real.exp (-c)*(2*δ)^s/(s.factorial:ℝ) := by
      unfold poissonWeight
      rw [div_pow]
      field_simp
      ring
    unfold w
    rw [e] at z
    exact z.trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos s))
  have smallNorm : ‖2*δ‖<1 := by
    simpa [Real.norm_eq_abs,abs_of_pos hd] using small
  have geo := summable_geometric_of_norm_lt_one smallNorm
  have summ := Summable.of_nonneg_of_le wp wb (geo.mul_left _)
  have zeroP : (∑ s∈Finset.range l,w s)=0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have h := Finset.mem_range.mp hs
    simp [w,ordinary_pathMass_no_shortcut a zero s i j (by omega)]
  have main : w l=Real.exp (-c)*(δ^l/(l.factorial:ℝ)) := by
    unfold w poissonWeight
    rw [ordinary_pathMass_shortest a (δ/c) zero l i j dist edge,div_pow]
    field_simp
    ring
  have tail : (∑' s : ℕ,w (s+(l+1))) ≤ Real.exp (-c)*((2*δ)^(l+1)/(1-2*δ)) := by
    have bb (s : ℕ) : w (s+(l+1))≤
        (Real.exp (-c)*(2*δ)^(l+1))*(2*δ)^s := by
      rw [mul_assoc,←pow_add]
      simpa [Nat.add_comm] using wb (s+(l+1))
    have f := (summable_nat_add_iff (l+1)).mpr summ
    calc
      _ ≤ ∑' s : ℕ,(Real.exp (-c)*(2*δ)^(l+1))*(2*δ)^s :=
        f.tsum_le_tsum bb (geo.mul_left _)
      _ = _ := by
        rw [tsum_mul_left,tsum_geometric_of_abs_lt_one (show |2*δ|<1 from by rw [abs_of_pos (by positivity)]; exact small)]
        ring
  have ee := summ.sum_add_tsum_nat_add (l+1)
  rw [Finset.sum_range_succ,zeroP,zero_add,main] at ee
  unfold unmarkedContinuousMass
  simp only [mul_one]
  rw [← ee]
  nlinarith

#print axioms uniform_short_clean_upper
end
end LeanSuite.PPTSlot
