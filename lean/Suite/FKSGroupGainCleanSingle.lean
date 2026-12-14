import Suite.FKSGroupGainRobustTieMean
import Suite.FKSGroupGainIndexedAdaptiveLedger
import Suite.FKSSamplingRelativeLinks

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t : Finset E} {τ σ ℓ : ℝ}

theorem TolerantSamplingDraw.gain_clean_single_one_side
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (e f : E) (hfT : f∈T.active) (hfA : f∈A.active)
    (heB : blockers ed (priceHigh h τ t) f={e})
    (hfB : blockers ed (priceHigh h τ s) e={f})
    (heL : lowInterference ed h τ t f≤σ*τ)
    (hfL : lowInterference ed h τ s e≤σ*τ)
    (heA : e∈A.active) :
    A.pivot e=f ∧ A.isStrict e := by
  classical
  have HU : A.usable e := ⟨heA,hfL⟩
  have HP := (A.pivot_spec e HU).1
  rw [hfB,Finset.mem_singleton] at HP
  have HT : Matching ed ({f}:Finset E) := by
    intro a ha b hb hne
    exact (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  have HI := T.insertion_test {f} (Finset.singleton_subset_iff.mpr hfT) (by simp) HT
  have HL := approximate_insertion_loss_bound ed h t {f} T.inhabitedEdges (σ*τ) HI
  simp only [Finset.sum_singleton,Finset.singleton_biUnion] at HL
  have HB := weight_blockers_high_low ed h τ t f
  unfold loss at HB
  rw [heB,Finset.sum_singleton] at HB
  refine ⟨HP,HU,?_⟩
  unfold TolerantSamplingDraw.offset loss
  rw [hfB,Finset.sum_singleton,HP]
  have hfPrice := A.price_high f hfA
  have hσ := mul_le_mul_of_nonneg_right A.σsmall A.τpos.le
  have hℓ := mul_le_mul_of_nonneg_right A.ℓsmall A.τpos.le
  nlinarith only [HL,HB,heL,hfPrice,hσ,hℓ,A.τpos]

/-- A kept opposing link endpoint cannot pay an active-star remainder
at the corresponding pivot: the actual opposing label itself
witnesses failure of the catalogue activation predicate. -/
theorem gain_clean_single_catalogue_inactive
    {C : Type} [DecidableEq C] {label : E→C}
    (B : RetainedStarCatalogue ed label) (T : Finset E) (e : E) (he : e∈T)
    (c : C) (hc : label e=c) : ¬B.creditData.active T c :=
  fun H => (H e he).1 hc

theorem TolerantSamplingDraw.gain_strict_ordinary_zero
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) (he : A.isStrict e)
    (c : E→Option V) : gainRobustOrdinary ed (A.kept c) e=0 := by
  simp [gainRobustOrdinary,TolerantSamplingDraw.kept,he]

#print axioms TolerantSamplingDraw.gain_clean_single_one_side
#print axioms gain_clean_single_catalogue_inactive
end
end FKS
