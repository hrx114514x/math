import Suite.FranklV22YZExteriorActualJointLawFusion

namespace FranklV22YZExteriorActualReturnExchangeability
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorReturnedPoolProjection
open scoped BigOperators
open Classical
variable {S R J : Type*} [Fintype S] [Fintype R] [Fintype J]

def permTuple {J : Type*} (π : Equiv.Perm (Fin 3)) : (Fin 3→J) ≃ (Fin 3→J) where
  toFun z j := z (π j)
  invFun z j := z (π.symm j)
  left_inv z := by funext j; simp
  right_inv z := by funext j; simp

def permReceiptTuple {S R : Type*} (π : Equiv.Perm (Fin 3)) :
    (R×(Fin 3→S)) ≃ (R×(Fin 3→S)) :=
  (Equiv.refl R).prodCongr (permTuple π)

def observedTuple (hist : S→J) (z : R×(Fin 3→S)) : Fin 3→J :=
  fun j=>hist (z.2 j)

noncomputable def originalJointTriple (p : S→ℝ) (receipt : S→R) (d : S)
    (z : R×(Fin 3→S)) : ℝ :=
  commonMass p receipt z.1*∏ j,commonLaw p receipt d z.1 (z.2 j)

theorem actual_triple_perm_law (p : S→ℝ) (receipt : S→R) (d : S)
    (π : Equiv.Perm (Fin 3)) (z : R×(Fin 3→S)) :
    originalJointTriple p receipt d (permReceiptTuple π z)=originalJointTriple p receipt d z := by
  unfold originalJointTriple
  change commonMass p receipt z.1*(∏ j,commonLaw p receipt d z.1 (z.2 (π j)))=_
  exact congrArg (fun x : ℝ=>commonMass p receipt z.1*x)
    (Equiv.prod_comp π (fun j : Fin 3=>commonLaw p receipt d z.1 (z.2 j)))

theorem observedTuple_perm (hist : S→J) (π : Equiv.Perm (Fin 3)) (z : R×(Fin 3→S)) :
    observedTuple hist (permReceiptTuple π z)=permTuple π (observedTuple hist z) := rfl

theorem actual_triple_history_mass_perm (p : S→ℝ) (receipt : S→R) (hist : S→J)
    (d : S) (π : Equiv.Perm (Fin 3)) (h : Fin 3→J) :
    commonMass (originalJointTriple p receipt d) (observedTuple hist) (permTuple π h)=
      commonMass (originalJointTriple p receipt d) (observedTuple hist) h := by
  classical
  unfold commonMass
  rw [←Equiv.sum_comp (permReceiptTuple π)]
  apply sum_congr rfl
  intro z _
  unfold commonJoint
  rw [observedTuple_perm,actual_triple_perm_law]
  simp only [Equiv.apply_eq_iff_eq]
  by_cases E : observedTuple hist z=h <;> simp [E]

theorem actual_triple_posterior_perm (p : S→ℝ) (receipt : S→R) (hist : S→J)
    (d : S) (π : Equiv.Perm (Fin 3)) (h : Fin 3→J)
    (M : 0<commonMass (originalJointTriple p receipt d) (observedTuple hist) h)
    (z0 z : R×(Fin 3→S)) :
    commonLaw (originalJointTriple p receipt d) (observedTuple hist) z0
      (permTuple π h) (permReceiptTuple π z)=
    commonLaw (originalJointTriple p receipt d) (observedTuple hist) z0 h z := by
  classical
  unfold commonLaw
  rw [actual_triple_history_mass_perm p receipt hist d π h,if_neg M.ne',if_neg M.ne']
  unfold commonJoint
  rw [observedTuple_perm,actual_triple_perm_law]
  simp only [Equiv.apply_eq_iff_eq]
  by_cases E : observedTuple hist z=h <;> simp [E]

/-- Exact exchangeability under a return permutation, with the same true
all-history conditioning, for any geometric or Boolean statistic transported
by that permutation. Zero mass cells are handled by the outer weight. -/
theorem actual_triple_posterior_event_perm (p : S→ℝ) (receipt : S→R) (hist : S→J)
    (d : S) (π : Equiv.Perm (Fin 3)) (h : Fin 3→J)
    (M : 0<commonMass (originalJointTriple p receipt d) (observedTuple hist) h)
    (z0 : R×(Fin 3→S)) (E F : (R×(Fin 3→S))→Prop)
    (EF : ∀ z,E (permReceiptTuple π z) ↔ F z) :
    oneReturnEvent
        (commonLaw (originalJointTriple p receipt d) (observedTuple hist) z0 (permTuple π h)) E =
      oneReturnEvent (commonLaw (originalJointTriple p receipt d) (observedTuple hist) z0 h) F := by
  classical
  unfold oneReturnEvent
  rw [←Equiv.sum_comp (permReceiptTuple π)]
  apply sum_congr rfl
  intro z _
  simp only [EF,actual_triple_posterior_perm p receipt hist d π h M z0 z]

end FranklV22YZExteriorActualReturnExchangeability
#print axioms FranklV22YZExteriorActualReturnExchangeability.actual_triple_posterior_event_perm
