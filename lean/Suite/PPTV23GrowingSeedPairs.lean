import Suite.PPTV23GrowingSeedZeros

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]

theorem hzero_seedQ_multiplication (d : B→ℝ) (y : B→ℂ) (i : B) :
    (∑ j,(growingSeedQ d d 0 i j:ℂ)*y j)=(d i:ℂ)^2*y i := by
  rw [Finset.sum_eq_single i]
  · simp [growingSeedQ]
  · intro j _ hj
    simp [growingSeedQ,Ne.symm hj]
  · simp

theorem hzero_chart_pair (d : B→ℝ) (i j : B) (ij : i≠j) :
    let t : ℂ := -((d i:ℂ)+(d j:ℂ))
    let z : ℂ := (d i:ℂ)*(d j:ℂ)
    let y : B→ℂ := Pi.single i (t-(d j:ℂ))+Pi.single j (-(t-(d i:ℂ)))
    (∀ b,(z+t*(d b:ℂ))*y b+∑ k,(growingSeedQ d d 0 b k:ℂ)*y k=0) ∧
      (∑ k,(t-(d k:ℂ))*y k)=0 := by
  dsimp only
  constructor
  · intro b
    rw [hzero_seedQ_multiplication]
    by_cases e : b=i
    · subst b; ring
    · by_cases f : b=j
      · subst b; ring
      · simp [Pi.single_apply,e,f,Ne.symm e,Ne.symm f]
  · let t : ℂ := -((d i:ℂ)+(d j:ℂ))
    change (∑ k,(t-(d k:ℂ))*((Pi.single i (t-(d j:ℂ)):B→ℂ)+
      (Pi.single j (-(t-(d i:ℂ))) : B→ℂ)) k)=0
    have sel (i : B) (c : ℂ) :
        (∑ k,(t-(d k:ℂ))*((Pi.single i c : B→ℂ) k))=(t-(d i:ℂ))*c := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h; simp [Pi.single_apply,h]
      · simp
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,sel]
    ring

#print axioms hzero_chart_pair
end
end LeanSuite.PPTSlot
