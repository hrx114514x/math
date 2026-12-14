import Suite.PPTV15RealGram
import Suite.PPTV15TestPolarization
import Suite.PPTV15LabelProjector
import Suite.PPTV15ProjectorSupport

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q F L D : Type} [Fintype Q] [Fintype F] [Fintype L] [Fintype D]
variable [DecidableEq Q] [DecidableEq L]
local notation "W" => D→ℂ
local notation "Z" => ((Q×L)×D)→ℂ
local notation "M" => Matrix ((Q×L)×D) ((Q×L)×D) ℂ

def realGroupedC0 (b : Q→L→L→F→W) : M :=
  gramFamily (fun j : Q×L×L×F =>
    overlapDifference (j.1,j.2.1) (j.1,j.2.2.1) (b j.1 j.2.1 j.2.2.1 j.2.2.2))

theorem realGroupedC0_pos (b : Q→L→L→F→W) : (realGroupedC0 b).PosSemidef := gramFamily_pos _

theorem realGroupedC0_ptWord (b : Q→L→L→F→W)
    (hb : ∀ q a a' i j, star (b q a a' i j)=b q a a' i j) : ptWord (realGroupedC0 b)=realGroupedC0 b := by
  simp only [realGroupedC0,gramFamily,ptWord_sum]
  apply Finset.sum_congr rfl
  rintro ⟨q,a,a',i⟩ _
  exact overlapDifference_gram_real_ptWord (q,a) (q,a') _ (hb q a a' i)

theorem realGroupedC0_kernel (K : Q→L→Submodule ℂ W) (b : Q→L→L→F→W)
    (hK : ∀ q a a', Submodule.span ℂ (Set.range (b q a a'))=K q a ⊓ K q a')
    (z : Z) (hz : realGroupedC0 b*ᵥz=0) (q : Q) :
    ∀ a a' (v : W), v∈K q a ⊓ K q a' → star v ⬝ᵥ (fun i => z ((q,a),i)) =
      star v ⬝ᵥ (fun i => z ((q,a'),i)) := by
  let zq : L×D→ℂ := fun p => z ((q,p.1),p.2)
  have es : overlapSpanGram (b q)*ᵥzq=0 := by
    apply (gramFamily_kernel _ zq).mpr
    rintro ⟨a,a',i⟩
    have e := (gramFamily_kernel _ z).mp hz (q,a,a',i)
    change star (overlapDifference (q,a) (q,a') (b q a a' i)) ⬝ᵥ z=0 at e
    rw [overlapDifference_dot] at e
    change star (overlapDifference a a' (b q a a' i)) ⬝ᵥ zq=0
    rw [overlapDifference_dot]
    exact e
  exact (overlapSpanGram_kernel (K q) (b q) (hK q) zq).mp es

theorem realGroupedC0_supported (K : Q→L→Submodule ℂ W) (b : Q→L→L→F→W)
    (hK : ∀ q a a' i, b q a a' i∈K q a ⊓ K q a')
    (P : Q×L→Matrix D D ℂ) (hP : ∀ a, (P a).IsHermitian)
    (hFix : ∀ q a v, v∈K q a → P (q,a)*ᵥv=v) :
    labelProjector P*realGroupedC0 b*labelProjector P=realGroupedC0 b := by
  unfold realGroupedC0 gramFamily
  apply support_finite_sum
  rintro ⟨q,a,a',i⟩ _
  let v := b q a a' i
  have hv := hK q a a' i
  let x := overlapDifference (q,a) (q,a') v
  have e : labelProjector P*ᵥx=x := by
    change labelProjector P*ᵥ(placeLabel (q,a) v-placeLabel (q,a') v)=_
    rw [Matrix.mulVec_sub,labelProjector_place,labelProjector_place,hFix q a v hv.1,hFix q a' v hv.2]
    rfl
  exact pairOuter_supported _ (labelProjector_hermitian P hP) _ _ e e

#print axioms realGroupedC0_ptWord
#print axioms realGroupedC0_kernel
#print axioms realGroupedC0_supported
end
end LeanSuite.PPTSlot
