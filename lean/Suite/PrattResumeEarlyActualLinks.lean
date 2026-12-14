import Suite.PrattResumeEarlyLiteralP

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3500000

def prattEarlyWeightRatio (σ : ℝ) (q p : ℕ) : ℝ :=
  prattEarlyRowWeight σ p / prattEarlyRowWeight σ q

/-- Actual proper-prime successor lists in the bounded window are
dominated by its exact progression row. In particular imposing the
source's long-multiplier condition can only decrease this sum. -/
theorem pratt_early_actual_links_le_progression (σ : ℝ) (q a n : ℕ)
    (hq : 1<q) (hqa : q≤a) (S : Finset ℕ)
    (hS : ∀ p∈S,p.Prime ∧ q∣p-1 ∧ a<p ∧ p≤a+n) :
    (∑ p∈S,prattEarlyWeightRatio σ q p)≤
      (q:ℝ)*Real.log q^σ*prattEarlyProgressionWeighted q a n (fun y=>prattEarlyRowWeight σ y) := by
  classical
  let W := (Finset.range n).filter (fun i=>(a+i+1).Prime ∧ (a+i+1)%q=1)
  let L := W.image (fun i=>a+i+1)
  have hInj : Function.Injective (fun i : ℕ=>a+i+1) := fun i j h=>by change a+i+1=a+j+1 at h; omega
  have hSub : S⊆L := by
    intro p hp
    obtain ⟨hP,hD,ha,hb⟩ := hS p hp
    obtain ⟨b,hb'⟩ := hD
    have hEq : p=q*b+1 := by omega
    have hMod : p%q=1 := by
      rw [hEq,Nat.add_mod]
      simp [Nat.mod_eq_of_lt hq]
    refine Finset.mem_image.mpr ⟨p-a-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,by omega⟩
    have hpEq : a+(p-a-1)+1=p := by omega
    rw [hpEq]
    exact ⟨hP,hMod⟩
  have hNL (p : ℕ) (hp : p∈L) : 1<p := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    omega
  have hEq (p : ℕ) : prattEarlyWeightRatio σ q p =
      ((q:ℝ)*Real.log q^σ)*prattEarlyRowWeight σ p := by
    have hqR : (1:ℝ) < (q:ℝ) := by exact_mod_cast hq
    have hQ : 0<(q:ℝ)*Real.log q^σ := by
      exact mul_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos hqR) _)
    unfold prattEarlyWeightRatio
    nth_rw 2 [prattEarlyRowWeight]
    rw [div_div_eq_mul_div, div_one,mul_comm]
  have H := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun p hp _=>
    pratt_early_row_weight_nonneg σ p (by exact_mod_cast hNL p hp))
  simp_rw [hEq]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity)
    (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))) _))
  refine H.trans_eq ?_
  unfold L W prattEarlyProgressionWeighted
  rw [Finset.sum_image (fun _ _ _ _ hh=>hInj hh),Finset.sum_filter]

#print axioms pratt_early_actual_links_le_progression
end
end Pratt
