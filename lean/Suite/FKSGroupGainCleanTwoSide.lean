import Suite.FKSGroupGainCleanSingle
import Suite.FKSGroupSmallOrdinary
import Suite.FKSGroupGainOrdinaryFeeBound
import Suite.FKSSamplingRobustFlip

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s : Finset E} {τ σ ℓ : ℝ}

/-- Exact finite two-neighbor budget on a nonboundary size-two side:
if neither endpoint is strict both endpoints must be tied. The
tree geometry is passed as its literal blocker union/intersection. -/
theorem TolerantSamplingDraw.gain_clean_two_side_both_tied
    (A : TolerantSamplingDraw ed h s τ σ ℓ)
    (side : Finset E) (e f g : E)
    (hu : blockers ed (priceHigh h τ s) e ∪ blockers ed (priceHigh h τ s) f=side)
    (hi : blockers ed (priceHigh h τ s) e ∩ blockers ed (priceHigh h τ s) f={g})
    (hW : (∑ j∈side,h j)-(h e+h f)≤2*σ*τ)
    (hEu : A.usable e) (hFu : A.usable f)
    (hEn : A.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ))
    (hFn : A.offset f∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ))
    (he : ¬A.isStrict e) (hf : ¬A.isStrict f) :
    A.isTied e ∧ A.isTied f := by
  have hg : g∈blockers ed (priceHigh h τ s) e∩blockers ed (priceHigh h τ s) f := by simp [hi]
  have hE := (A.pivot_spec e hEu).2 g (Finset.mem_inter.mp hg).1
  have hF := (A.pivot_spec f hFu).2 g (Finset.mem_inter.mp hg).2
  have Hsum := Finset.sum_union_inter (s₁:=blockers ed (priceHigh h τ s) e)
    (s₂:=blockers ed (priceHigh h τ s) f) (f:=h)
  rw [hu,hi,Finset.sum_singleton] at Hsum
  have hAux : A.offset e+A.offset f≤2*σ*τ := by
    unfold TolerantSamplingDraw.offset loss
    linarith only [Hsum,hE,hF,hW]
  have hEL : -(ℓ+6*σ)*τ≤A.offset e :=
    le_of_not_gt (fun H=>he ⟨hEu,H⟩)
  have hFL : -(ℓ+6*σ)*τ≤A.offset f :=
    le_of_not_gt (fun H=>hf ⟨hFu,H⟩)
  have hSlack : 0≤σ*τ := mul_nonneg A.σpos.le A.τpos.le
  have hEU : A.offset e≤(ℓ+20*σ)*τ := by
    linarith only [hAux,hFL,hSlack]
  have hFU : A.offset f≤(ℓ+20*σ)*τ := by
    linarith only [hAux,hEL,hSlack]
  exact ⟨⟨hEu,hEL,le_of_not_gt (fun E=>hEn ⟨E,hEU⟩)⟩,
    ⟨hFu,hFL,le_of_not_gt (fun F=>hFn ⟨F,hFU⟩)⟩⟩

/-- A clean star center with upper bound on its component price loss
is strict without conditioning the tie choices. -/
theorem TolerantSamplingDraw.gain_clean_star_center_strict
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E)
    (he : A.usable e)
    (hW : (∑ j∈blockers ed (priceHigh h τ s) e,h j)-h e≤2*σ*τ) :
    A.isStrict e := by
  have Hmem := (A.pivot_spec e he).1
  have Hp : τ≤h (A.pivot e) := (Finset.mem_filter.mp (Finset.mem_filter.mp Hmem).1).2
  refine ⟨he,?_⟩
  unfold TolerantSamplingDraw.offset loss
  have hσ := mul_le_mul_of_nonneg_right A.σsmall A.τpos.le
  have hℓ := mul_le_mul_of_nonneg_right A.ℓsmall A.τpos.le
  nlinarith only [hW,Hp,hσ,hℓ,A.τpos]

#print axioms TolerantSamplingDraw.gain_clean_two_side_both_tied
#print axioms TolerantSamplingDraw.gain_clean_star_center_strict
end
end FKS
