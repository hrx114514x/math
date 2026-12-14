import Suite.FranklV10MaskedConcreteChain
import Suite.FranklV10MaskedCoarsen
import Suite.FranklV10MaskedActual

namespace FranklV10MaskedTraceProduct
open Finset FranklV10MaskedProduct FranklV10MaskedActual FranklV10MaskedConcreteChain FranklV10MaskedCoarsen
noncomputable section

def zipHistory : (k : ℕ) → History k → History k → History k
  | 0, _, _ => ()
  | k+1, h, j => (zipHistory k h.1 j.1,h.2 && j.2)

theorem trace_intersection {U V : Type*} (x : U→ℕ→Bool) (y : V→ℕ→Bool)
    (k : ℕ) (w : U×V) :
    trace (fun wij j => x wij.1 j && y wij.2 j) k w =
      zipHistory k (trace x k w.1) (trace y k w.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (trace (fun wij j => x wij.1 j && y wij.2 j) k w,x w.1 k && y w.2 k) =
      (zipHistory k (trace x k w.1) (trace y k w.2),x w.1 k && y w.2 k)
    rw [ih]

theorem fiber_as_event {U A : Type*} (S : Finset U) (p : U→ℝ) (f : U→A) (a : A)
    [DecidableEq A] :
    fiberMass S p f a=eventMass S p (fun w => f w=a) := by
  unfold fiberMass eventMass
  rw [sum_filter]

theorem fiber_bit_as_event {U A : Type*} (S : Finset U) (p : U→ℝ) (f : U→A) (a : A)
    (b : U→Bool) [DecidableEq A] :
    fiberMass (S.filter (fun w => b w=true)) p f a =
      eventMass S p (fun w => f w=a ∧ b w=true) := by
  unfold fiberMass eventMass
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro w hw
  by_cases hf : f w=a <;> cases hb : b w <;> simp [hf,hb]

local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

/-- Exact product factorization at any recursively encoded pair of
left/output histories. Both the total mass and successful mass factor
as genuine probabilities, before dividing to form the forecast. -/
theorem traced_joint_masses {U V : Type*} (S : Finset U) (T : Finset V) (p : U→ℝ) (q : V→ℝ)
    (x : U→ℕ→Bool) (y : V→ℕ→Bool) (k : ℕ) (b : History k × History k) :
    let z := fun (w : U×V) j => x w.1 j && y w.2 j
    let obs := fun (w : U×V) => (trace x k w.1,trace z k w)
    let rightObs := fun w => zipHistory k b.1 (trace y k w)
    fiberMass (S×ˢT) (fun w => p w.1*q w.2) obs b =
      fiberMass S p (trace x k) b.1*fiberMass T q rightObs b.2 ∧
    fiberMass ((S×ˢT).filter (fun w => z w k=true)) (fun w => p w.1*q w.2) obs b =
      fiberMass (S.filter (fun w => x w k=true)) p (trace x k) b.1 *
        fiberMass (T.filter (fun w => y w k=true)) q rightObs b.2 := by
  dsimp only
  set z := fun (w : U×V) j => x w.1 j && y w.2 j with hz
  set L := fun w : U => trace x k w=b.1
  set R := fun w : V => zipHistory k b.1 (trace y k w)=b.2
  have he (w : U×V) : (trace x k w.1,trace z k w)=b ↔ L w.1 ∧ R w.2 := by
    change (trace x k w.1,trace z k w)=(b.1,b.2) ↔ _
    rw [Prod.mk.injEq,hz,trace_intersection]
    constructor
    · rintro ⟨h,j⟩
      exact ⟨h,by simpa only [L,R,h] using j⟩
    · rintro ⟨h,j⟩
      exact ⟨h,by simpa only [L,R,h] using j⟩
  constructor
  · simp only [fiber_as_event]
    have hmass := eventMass_congr (S×ˢT) (fun w => p w.1*q w.2)
      (fun w => (trace x k w.1,trace z k w)=b) (fun w => L w.1 ∧ R w.2) (fun w _ => he w)
    rw [hmass,product_cells S T p q L R]
  · simp only [fiber_bit_as_event]
    have hmass := eventMass_congr (S×ˢT) (fun w => p w.1*q w.2)
      (fun w => (trace x k w.1,trace z k w)=b ∧ z w k=true)
      (fun w => (L w.1 ∧ x w.1 k=true) ∧ (R w.2 ∧ y w.2 k=true)) (by
        intro w _
        change ((trace x k w.1,trace z k w)=b ∧ z w k=true) ↔ _
        rw [he w,hz]
        simp only [Bool.and_eq_true]
        tauto)
    rw [hmass,product_cells S T p q (fun w => L w ∧ x w k=true) (fun w => R w ∧ y w k=true)]

end
end FranklV10MaskedTraceProduct
#print axioms FranklV10MaskedTraceProduct.traced_joint_masses
