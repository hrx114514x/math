import Suite.PPTV15Replacement

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section
variable {R A F : Type} [Fintype R] [DecidableEq R] [Fintype F]

local notation "W" => (R → A) → ℂ
local notation "M" => Matrix (R → A) (R → A) ℂ

def wordReplace (α : A → ℂ) (r : R) (u : A → ℂ) : W :=
  tensorProductVec (Function.update (fun _ => α) r u)
def wordDouble (α : A → ℂ) (r s : R) (u v : A → ℂ) : W :=
  tensorProductVec (Function.update (Function.update (fun _ => α) r u) s v)

theorem designated_pair_sum (α : A → ℂ) (r s : R) (u v : F → A → ℂ)
    (hu : ∑ i, u i=α) (hv : ∑ i, v i=α) :
    (∑ i, ∑ j, symmetricOuter (wordReplace α r (u i)) (wordReplace α s (v j))) =
      pairOuter (tensorProductVec (fun _ => α) : W) (tensorProductVec (fun _ => α)) := by
  apply sum_symmetric_outer
  · exact sum_one_replacement (fun _ => α) r u hu
  · exact sum_one_replacement (fun _ => α) s v hv

/-- The manuscript's actual diagonal test block: all twelve ordered
pairs of four slots normalize to one copy of the anchor projector.
The labels can be restricted by passing to their finite subtype;
zero extensions are also allowed. -/
theorem diagonal_test_block_realizes_anchor (S : Finset R) (hS : S.card=4)
    (α : A → ℂ) (u : R → F → A → ℂ) (hu : ∀ r ∈ S, ∑ i, u r i = α) :
    (∑ r ∈ S, ∑ s ∈ S.erase r, (1/12:ℂ) •
      (∑ i, ∑ j, symmetricOuter (wordReplace α r (u r i)) (wordReplace α s (u s j)))) =
      pairOuter (tensorProductVec (fun _ => α) : W) (tensorProductVec (fun _ => α)) := by
  classical
  let K : M := pairOuter (tensorProductVec (fun _ => α)) (tensorProductVec (fun _ => α))
  have h (r : R) (hr : r ∈ S) :
      (∑ s ∈ S.erase r, (1/12:ℂ) •
        (∑ i, ∑ j, symmetricOuter (wordReplace α r (u r i)) (wordReplace α s (u s j)))) =
        (3:ℕ) • ((1/12:ℂ) • K) := by
    calc
      _ = ∑ s ∈ S.erase r, (1/12:ℂ) • K := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [designated_pair_sum _ _ _ _ _ (hu _ hr) (hu _ (Finset.mem_of_mem_erase hs))]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_erase_of_mem hr,hS]
  change (∑ r ∈ S, _) = K
  calc
    _ = ∑ r ∈ S, (3:ℕ) • ((1/12:ℂ) • K) := Finset.sum_congr rfl h
    _ = K := by
      rw [Finset.sum_const,hS]
      ext i j
      norm_num [Matrix.smul_apply,smul_eq_mul,nsmul_eq_mul] <;> ring

/-- The cross-test block normalization for four chosen distinct slots.
Each double replacement is the actual tensor product vector. The two
finite sums factor by the ordered product of the label sets. -/
theorem cross_test_block_realizes_anchor (α : A → ℂ)
    (r s r' s' : R) (hrr : r ≠ r') (hss : s ≠ s')
    (a b a' b' : F → A → ℂ)
    (ha : ∑ i, a i=α) (hb : ∑ j, b j=α)
    (ha' : ∑ i, a' i=α) (hb' : ∑ j, b' j=α) :
    (∑ i : F×F, ∑ j : F×F,
      symmetricOuter (wordDouble α r r' (a i.1) (a' i.2))
        (wordDouble α s s' (b j.1) (b' j.2))) =
      pairOuter (tensorProductVec (fun _ => α) : W) (tensorProductVec (fun _ => α)) := by
  apply sum_symmetric_outer
  · rw [Fintype.sum_prod_type]
    exact sum_two_replacements (fun _ => α) r r' hrr a a' ha ha'
  · rw [Fintype.sum_prod_type]
    exact sum_two_replacements (fun _ => α) s s' hss b b' hb hb'

#print axioms diagonal_test_block_realizes_anchor
#print axioms cross_test_block_realizes_anchor
end
end LeanSuite.PPTSlot
