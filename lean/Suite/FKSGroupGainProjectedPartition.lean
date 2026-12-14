import Suite.FKSGroupGainTolerantPartition
import Suite.FKSGroupGainHighProjection

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s : Finset E} {τ σ ℓ : ℝ}

theorem TolerantSamplingDraw.kept_pivot_high
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (e : E) (he : A.kept c e) :
    A.pivot e ∈ priceHigh h τ Finset.univ := by
  have HU : A.usable e := he.elim (fun H => H.1) (fun H => H.1.1)
  have H := (Finset.mem_filter.mp (A.pivot_spec e HU).1).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp H).2⟩

def TolerantSamplingDraw.gainHighLabel
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (e : {e : E // e∈priceHigh h τ Finset.univ}) :
    {e : E // e∈priceHigh h τ Finset.univ}⊕{e : E // e∈priceHigh h τ Finset.univ} :=
  if H : A.kept c e.1 then Sum.inl ⟨A.pivot e.1,A.kept_pivot_high c e.1 H⟩ else Sum.inr e

theorem TolerantSamplingDraw.gainHighLabel_map
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (e : {e : E // e∈priceHigh h τ Finset.univ}) :
    Sum.map Subtype.val Subtype.val (A.gainHighLabel c e)=A.label c e.1 := by
  unfold TolerantSamplingDraw.gainHighLabel TolerantSamplingDraw.label
  split <;> simp_all

theorem TolerantSamplingDraw.gainHighLabel_partition
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V) :
    CliquePartition (fun e : {e : E // e∈priceHigh h τ Finset.univ} => ed e.1)
      (A.gainHighLabel c) := by
  intro e f hE
  apply A.partition c e.1 f.1
  rw [← A.gainHighLabel_map c e,← A.gainHighLabel_map c f,hE]

theorem TolerantSamplingDraw.gainHighLabel_kept
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (e : {e : E // e∈priceHigh h τ Finset.univ}) (he : A.kept c e.1) :
    ∃ f∈gainHighProject (priceHigh h τ Finset.univ) s,A.gainHighLabel c e=Sum.inl f := by
  let f : {e : E // e∈priceHigh h τ Finset.univ} := ⟨A.pivot e.1,A.kept_pivot_high c e.1 he⟩
  refine ⟨f,?_,?_⟩
  · have HU : A.usable e.1 := he.elim (fun H => H.1) (fun H => H.1.1)
    exact (gainHighProject_mem _ _ f).mpr
      ((Finset.mem_filter.mp (Finset.mem_filter.mp (A.pivot_spec e.1 HU).1).1).1)
  · exact dif_pos he

theorem TolerantSamplingDraw.gainHighLabel_unkept
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (e : {e : E // e∈priceHigh h τ Finset.univ}) (he : ¬A.kept c e.1) :
    A.gainHighLabel c e=Sum.inr e :=
  dif_neg he

#print axioms TolerantSamplingDraw.gainHighLabel_partition
#print axioms TolerantSamplingDraw.gainHighLabel_kept
end
end FKS
