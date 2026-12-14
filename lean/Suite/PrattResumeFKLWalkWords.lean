import Suite.PrattResumeFKLMatrixWalk
import Suite.PrattResumeLastException

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000
variable {A : Type*} [DecidableEq A] [Fintype A]

/-- Each multiplier word is stored in reverse order so its final edge
    appears first, matching the backwards matrix row orientation. -/
def prattFKLWalkWords (S : Finset ℕ) (ok : A→A→ℕ→Prop)
    [∀ b a,DecidablePred (ok b a)] : ℕ→A→A→Finset (List ℕ)
  | 0,b,a => if b=a then {[]} else ∅
  | n+1,b,a => Finset.univ.biUnion (fun c : A=>
      (S.filter (ok b c)).biUnion (fun m=>
        (prattFKLWalkWords S ok n c a).image (List.cons m)))

def prattFKLWalkKernel (S : Finset ℕ) (ok : A→A→ℕ→Prop)
    [∀ b a,DecidablePred (ok b a)] (w : ℕ→ℝ) (b a : A) : ℝ :=
  ∑ m∈S.filter (ok b a),w m

theorem fkl_word_weight_nonneg (w : ℕ→ℝ) (h : ∀ m,0≤w m) (l : List ℕ) :
    0≤(l.map w).prod := by
  induction l with
  | nil => simp
  | cons m l ih => exact mul_nonneg (h _) ih

/-- The matrix bounds every actual finite multiplier-word set, allowing
    even for multiple intermediate state witnesses per reverse word. -/
theorem pratt_fkl_walk_word_mass (S : Finset ℕ) (ok : A→A→ℕ→Prop)
    [∀ b a,DecidablePred (ok b a)] (w : ℕ→ℝ) (hw : ∀ m,0≤w m)
    (n : ℕ) (b a : A) :
    ∑ l∈prattFKLWalkWords S ok n b a,(l.map w).prod ≤
      fklMatrixWalk (prattFKLWalkKernel S ok w) n b a := by
  classical
  induction n generalizing b with
  | zero => by_cases H : b=a <;> simp [prattFKLWalkWords,fklMatrixWalk,H]
  | succ n ih =>
    simp only [prattFKLWalkWords,fklMatrixWalk,prattFKLWalkKernel]
    calc
      _ ≤ ∑ c : A,∑ l∈(S.filter (ok b c)).biUnion
           (fun m=>(prattFKLWalkWords S ok n c a).image (List.cons m)),(l.map w).prod :=
        pratt_biUnion_nonneg_sum _ _ _ (fkl_word_weight_nonneg w hw)
      _ ≤ ∑ c : A, (∑ m∈S.filter (ok b c),w m)*fklMatrixWalk (prattFKLWalkKernel S ok w) n c a := by
        apply Finset.sum_le_sum
        intro c _
        rw [Finset.sum_mul]
        refine (pratt_biUnion_nonneg_sum _ _ _ (fkl_word_weight_nonneg w hw)).trans ?_
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.sum_image (fun _ _ _ _ E=>(List.cons.inj E).2)]
        simp only [List.map_cons,List.prod_cons]
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih c) (hw _)

#print axioms pratt_fkl_walk_word_mass
end
end Pratt
