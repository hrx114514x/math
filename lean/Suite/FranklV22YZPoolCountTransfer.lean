import Suite.FranklV22ThreeCopyFairReturns
import Suite.FranklV10MaskedCoarsen

namespace FranklV22YZPoolCountTransfer
open Finset FranklV10MaskedCoarsen FranklV22ThreeCopyFairReturns
noncomputable section
variable {A R : Type*} [Fintype A] [DecidableEq R]

/-- The posterior one-arm omission on a split-count receipt is exactly
one half by source-style arm-swap invariance, even for weighted inputs. -/
theorem weighted_split_omission_half (p : A×A→ℝ) (rec : A×A→R)
    (on : A→Bool) (r : R)
    (hsym : ∀ z,p z.swap=p z) (hrec : ∀ z,rec z.swap=rec z) :
    let den := ∑ z : A×A,if rec z=r ∧ on z.1≠on z.2 then p z else 0
    let num := ∑ z : A×A,if rec z=r ∧ second_active on z then p z else 0
    0<den → num/den=1/2 := by
  dsimp only
  intro hd
  have hh := fair_orientation p rec on r hsym hrec
  dsimp only at hh
  have he : (∑ z : A×A,if rec z=r ∧ on z.1≠on z.2 then p z else 0) =
      (∑ z : A×A,if rec z=r ∧ first_active on z then p z else 0)+
      (∑ z : A×A,if rec z=r ∧ second_active on z then p z else 0) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    unfold first_active second_active
    have dich (b : Bool) : b=true ∨ b=false := by cases b <;> simp
    rcases dich (on z.1) with h₁|h₁ <;>
      rcases dich (on z.2) with h₂|h₂ <;> simp [h₁,h₂]
  apply (div_eq_iff hd.ne').mpr
  linarith only [hh,he]

/-- Replacing a pool-bit conditional receiver by the actual output
transition leaves a nonnegative information charge. The prefix maps
here are the pool prefix and the count-prefix refinement. -/
theorem true_receiver_nonnegative {Ω U K : Type*} [DecidableEq U] [Fintype U]
    [DecidableEq K] [Fintype K] (S : Finset Ω) (p : Ω→ℝ)
    (hp : ∀ w∈S,0≤p w) (bit : Ω→Bool) (pool : Ω→U) (count : Ω→K) :
    0≤conditionalEntropy S p bit pool -
      conditionalEntropy S p bit (fun w => (pool w,count w)) := by
  apply sub_nonneg.mpr
  exact conditional_entropy_coarsen S p hp bit (fun w => (pool w,count w)) Prod.fst

end
end FranklV22YZPoolCountTransfer
#print axioms FranklV22YZPoolCountTransfer.weighted_split_omission_half
#print axioms FranklV22YZPoolCountTransfer.true_receiver_nonnegative
