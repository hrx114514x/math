import Suite.FranklV22ThreeCopyFlagAverage

namespace FranklV22ThreeCopyUnionRepair
open Finset
noncomputable section
variable {T I A B : Type*} [Fintype T] [Fintype I] [DecidableEq A] [DecidableEq B]

/-- A repair can change the output union only on an arm disagreement.
This is the finite, joint-law union bound, needing no independence
assumption about the individual repair errors. -/
theorem union_repair (P : T→ℝ) (old new : T→I→A) (union : (I→A)→B)
    (hp : ∀ z,0≤P z) :
    (∑ z,if union (old z)≠union (new z) then P z else 0)≤
      ∑ i,∑ z,if old z i≠new z i then P z else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  have hn (i : I) : 0≤(if old z i≠new z i then P z else 0) := by
    split_ifs <;> first | exact hp z | exact le_rfl
  split_ifs with hn'
  · have he : ∃ i,old z i≠new z i := by
      by_contra h
      push_neg at h
      exact hn' (congrArg union (funext h))
    obtain ⟨i,hi⟩ := he
    have h := single_le_sum (fun j _ => hn j) (mem_univ i)
    simpa only [if_pos hi] using h
  · exact sum_nonneg (fun i _ => hn i)

end
end FranklV22ThreeCopyUnionRepair
#print axioms FranklV22ThreeCopyUnionRepair.union_repair
