import Suite.PPTV15CompletionPT
import Suite.PPTV15C0Gram

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {F L D : Type} [Fintype F] [Fintype L] [Fintype D] [DecidableEq L]
local notation "W" => D→ℂ
local notation "Z" => L×D→ℂ
local notation "M" => Matrix (L×D) (L×D) ℂ

def overlapSpanGram (b : L→L→F→W) : M :=
  gramFamily (fun j : L×L×F => overlapDifference j.1 j.2.1 (b j.1 j.2.1 j.2.2))

theorem overlapSpanGram_pos (b : L→L→F→W) : (overlapSpanGram b).PosSemidef := gramFamily_pos _

theorem overlapSpanGram_kernel (K : L→Submodule ℂ W) (b : L→L→F→W)
    (hb : ∀ a a', Submodule.span ℂ (Set.range (b a a'))=K a⊓K a') (z : Z) :
    overlapSpanGram b*ᵥz=0 ↔ ∀ a a' (u : W), u∈K a⊓K a' →
      star u ⬝ᵥ (fun i => z (a,i)) = star u ⬝ᵥ (fun i => z (a',i)) := by
  rw [overlapSpanGram,gramFamily_kernel]
  constructor
  · intro h a a' u hu
    have hu' : u∈Submodule.span ℂ (Set.range (b a a')) := by rwa [hb]
    let f : W→ₗ[ℂ] ℂ :=
      { toFun := fun v => star (fun i => z (a,i)) ⬝ᵥ v - star (fun i => z (a',i)) ⬝ᵥ v
        map_add' := fun x y => by simp only [dotProduct_add]; ring
        map_smul' := fun m x => by simp [dotProduct_smul,smul_eq_mul]; ring }
    have hs : Submodule.span ℂ (Set.range (b a a'))≤LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro v ⟨j,rfl⟩
      have e := h (a,a',j)
      change star (overlapDifference a a' (b a a' j)) ⬝ᵥ z=0 at e
      rw [overlapDifference_dot,sub_eq_zero] at e
      change f (b a a' j)=0
      apply sub_eq_zero.mpr
      have flip (u v : W) : star (star u ⬝ᵥ v)=star v ⬝ᵥ u :=
        (Matrix.star_dotProduct (v := v) (w := u)).symm
      simpa only [flip] using congrArg star e
    have hf : f u=0 := hs hu'
    change star (fun i => z (a,i)) ⬝ᵥ u - star (fun i => z (a',i)) ⬝ᵥ u =0 at hf
    have flip (u v : W) : star (star u ⬝ᵥ v)=star v ⬝ᵥ u :=
      (Matrix.star_dotProduct (v := v) (w := u)).symm
    simpa only [flip] using congrArg star (sub_eq_zero.mp hf)
  · rintro h ⟨a,a',j⟩
    change star (overlapDifference a a' (b a a' j)) ⬝ᵥ z=0
    rw [overlapDifference_dot,sub_eq_zero]
    apply h
    rw [← hb]
    exact Submodule.subset_span ⟨j,rfl⟩

theorem overlapDifference_gram_real_ptWord (a a' : L) (v : W) (hv : ∀ d, star (v d)=v d) :
    ptWord (gramRankOne (overlapDifference a a' v))=gramRankOne (overlapDifference a a' v) := by
  have hh (l : L) (d : D) : star (overlapDifference a a' v (l,d))=overlapDifference a a' v (l,d) := by
    simp only [overlapDifference]
    split_ifs <;> simp [star_sub,hv]
  have e (l : L) (d : D) : overlapDifference a a' v (l,d) =
        ((if l=a then 1 else 0) - (if l=a' then 1 else 0))*v d := by
    simp only [overlapDifference]
    split_ifs <;> ring
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [ptWord,gramRankOne,hh]
  simp only [e]
  ring

/-- Choosing a given real spanning family of each overlap provides the
actual PSD C0 with the same exact kernel and with the requisite
partial-transpose invariance. No arbitrary complex basis is used. -/
theorem overlapSpanGram_real_ptWord (b : L→L→F→W)
    (hb : ∀ a a' j d, star (b a a' j d)=b a a' j d) :
    ptWord (overlapSpanGram b)=overlapSpanGram b := by
  simp only [overlapSpanGram,gramFamily,ptWord_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact overlapDifference_gram_real_ptWord j.1 j.2.1 _ (hb j.1 j.2.1 j.2.2)

#print axioms overlapSpanGram_kernel
#print axioms overlapSpanGram_real_ptWord
end
end LeanSuite.PPTSlot
