import Suite.PPTV15SlotOps

namespace LeanSuite.PPTSlot
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

def prefixWord {R : Type} [Sub R] {n : ℕ} (a b : Fin n → R) (j i : Fin n) : R :=
  if i.val < j.val then a i-b i else if i=j then b i else a i

theorem actual_tensor_telescoping {R : Type} [CommRing R] (n : ℕ) (a b : Fin n → R) :
    ∏ i, a i = (∑ j, ∏ i, prefixWord a b j i) + ∏ i, (a i-b i) := by
  induction n with
  | zero =>
      simp [prefixWord]
  | succ n IH =>
      rw [Fin.prod_univ_succ a, Fin.sum_univ_succ,Fin.prod_univ_succ (fun i => a i-b i)]
      have first : (∏ i, prefixWord a b (0 : Fin (n+1)) i) = b 0 * ∏ i : Fin n, a i.succ := by
        rw [Fin.prod_univ_succ]
        simp [prefixWord,Fin.succ_ne_zero]
      have follow (j : Fin n) :
          (∏ i, prefixWord a b j.succ i) =
            (a 0-b 0) * ∏ i : Fin n, prefixWord (a ∘ Fin.succ) (b ∘ Fin.succ) j i := by
        rw [Fin.prod_univ_succ]
        congr 1
        · simp [prefixWord]
        · apply Finset.prod_congr rfl
          intro i _
          simp [prefixWord,Function.comp_def]
      rw [first]
      simp_rw [follow]
      rw [← Finset.mul_sum,add_assoc,← mul_add]
      have e := IH (a ∘ Fin.succ) (b ∘ Fin.succ)
      simp only [Function.comp_apply] at e
      rw [← e]
      ring

#print axioms actual_tensor_telescoping
end LeanSuite.PPTSlot
