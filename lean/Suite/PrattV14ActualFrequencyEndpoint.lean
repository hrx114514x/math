import Suite.PrattV14FourierCRTProduct
import Suite.PrattV14FourierIntervalError

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

/-- Actual averaging of the product of the manuscript's divisor-conductor
    characters in an integer interval. The main term is exactly its
    common-denominator frequency congruence, with error at most D. -/
theorem actual_frequency_interval_endpoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D q N : ℕ) (hD : Squarefree D) [NeZero D]
    (r : ι→ℕ) (hr : ∀ i,r i∣D) [∀ i,NeZero (r i)] (a : ι→ℤ) :
    ‖(∑ j∈Finset.range N, ∏ i, ZMod.stdAddChar (N:=r i)
        ((a i:ZMod (r i))*squarefreeNegInvPerm (r i) (hD.squarefree_of_dvd (hr i)) ((q+j:ℕ):ZMod (r i)))) -
      (if (D:ℤ)∣∑ i,Int.ofNat (D/r i)*a i then (N:ℂ) else 0)‖ ≤ (D:ℝ) := by
  let F : ℤ := ∑ i,Int.ofNat (D/r i)*a i
  let t : ZMod D := ∑ i,((D/r i:ℕ):ZMod D)*(a i:ZMod D)
  have HF : (F:ZMod D)=t := by
    change (((∑ i,Int.ofNat (D/r i)*a i : ℤ)):ZMod D) = _
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_mul]
    change ((Int.ofNat (D/r i):ℤ):ZMod D)*(a i:ZMod D) =
      ((D/r i:ℕ):ZMod D)*(a i:ZMod D)
    exact congrArg (fun z : ZMod D => z*(a i:ZMod D)) (Int.cast_natCast (D/r i))
  have Ht : t=0 ↔ (D:ℤ)∣F := by
    rw [← HF,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have H := character_perm_interval_endpoint_error D N q (squarefreeNegInvPerm D hD) t
  rw [if_congr Ht rfl rfl] at H
  simp_rw [primitive_characters_common_modulus D hD r hr a]
  exact H

#print axioms actual_frequency_interval_endpoint
end
end Pratt
