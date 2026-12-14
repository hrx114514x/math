import Suite.FranklV10MaskedCoarsen
import Suite.FranklV10MaskedConcreteTotal

namespace FranklV10MaskedInformation
open Finset FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedProduct
open FranklV10MaskedConcreteChain FranklV10MaskedConcreteTotal FranklV10MaskedCoarsen
noncomputable section
variable {W : Type*}

local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

theorem fiber_prefix (S : Finset W) (p : W→ℝ) (bits : W→ℕ→Bool)
    (k : ℕ) (h : History k) [DecidableEq (History k)] :
    fiberMass S p (trace bits k) h = prefixMass S p bits k h := by
  classical
  unfold fiberMass prefixMass eventMass
  rw [sum_filter]
  apply sum_congr rfl
  intro w hw
  by_cases hh : trace bits k w=h
  · simp only [if_pos hh]
  · simp only [if_neg hh]

theorem fiber_appended (S : Finset W) (p : W→ℝ) (bits : W→ℕ→Bool)
    (k : ℕ) (h : History k) [DecidableEq (History k)] :
    fiberMass (S.filter (fun w => bits w k=true)) p (trace bits k) h =
      appendedMass S p bits k h true := by
  classical
  unfold fiberMass appendedMass eventMass
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro w hw
  by_cases hh : trace bits k w=h <;> cases hb : bits w k <;> simp [hh,hb]

/-- This is the exact first inequality in (1), in terms of the true finite
conditional entropy after jointly disclosing the left and output prefixes.
The law may be any normalized finite coupling on the paired samples. -/
theorem entropy_disclose_prefix (S : Finset W) (p : W→ℝ) (X Z : W→ℕ→Bool)
    (hn : ∀ w∈S,0≤p w) (hp : ∑ w∈S,p w=1) (n : ℕ) :
    (∑ k∈range n,conditionalEntropy S p (fun w => Z w k)
      (fun w => (trace X k w,trace Z k w)))≤prefixEntropy S p Z n := by
  classical
  rw [concrete_entropy_chain S p Z hn hp n]
  apply sum_le_sum
  intro k hk
  have he := conditional_entropy_coarsen S p hn (fun w => Z w k)
    (fun w => (trace X k w,trace Z k w)) Prod.snd
  refine he.trans_eq ?_
  unfold conditionalEntropy
  apply sum_congr rfl
  intro h hh
  change fiberMass S p (trace Z k) h * bitEntropy
    (fiberMass (S.filter (fun w => Z w k=true)) p (trace Z k) h / fiberMass S p (trace Z k) h)=_
  rw [fiber_prefix,fiber_appended]

end
end FranklV10MaskedInformation
#print axioms FranklV10MaskedInformation.entropy_disclose_prefix
