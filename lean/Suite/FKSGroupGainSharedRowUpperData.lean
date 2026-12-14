import Suite.FKSGroupGainOneRowUpper
import Suite.FKSGroupGainUniformLedger
import Suite.FKSGroupGainTestedCleanRow

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_shared_good_row_data (ed : E→Finset V) (h x : E→ℝ) (τ σ ℓ : ℝ)
    (p : Finset E→ℝ) (bad : Finset (Finset E)) (s t : Finset E)
    (hp : ∀ t,0≤p t) (ht : 0<p t) (htb : t∉bad)
    (hx : Feasible ed x) (hmin : ∀ e,2≤(ed e).card) (hi : Function.Injective ed)
    (hw : ∀ e∈priceHigh h τ Finset.univ,0≤edgeMass ed x e∧edgeMass ed x e≤marginal p e)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (v₀ : V)
    (F : (E→Option V)→ℝ) :
    let H := priceHigh h τ Finset.univ
    let ed' (e : GainHighLabelType h τ) := ed e.1
    let x' (e : GainHighLabelType h τ) := x e.1
    let sample := gainHighProject H
    let keep (t : Finset E) (e : GainHighLabelType h τ) := t∉bad ∧ gainLowCost ed h H t e.1≤σ*τ
    let exceptional (t : Finset E) := decide (t∈bad)
    (∀ c,
        let B := gainReservedCatalogue ed' (A.gainHighLabel c) x' (sample s) v₀
          (gain_feasible_high_subtype x H hx) (A.gainHighLabel_partition c)
          (fun e=>hmin e.1) (fun _ _ hk=>Subtype.ext (hi hk))
        ∃ cover : Finset E→GainHighLabelType h τ→GainHighLabelType h τ,
          (∀ e,B.isLeaf e → keep t e → B.creditData.active (sample t) (A.gainHighLabel c e) →
            cover t e∈sample t ∧ B.leaf e∈ed' (cover t e)) ∧
          F c=(∑ e∈sample t,gainRobustOrdinary ed' (fun e=>A.kept c e.1) e)+
            B.gainIndexedAdaptiveRemainder x' sample keep exceptional cover t) →
    ∃ (K : ∀ c,GainDirtyCostRow A c) (DF : (E→Option V)→ℝ),
      (∀ c,F c = (∑ e : ↥(priceHigh h τ t),gainRobustOrdinary ed (A.kept c) e.1)+
        (∑ e : ↥(priceHigh h τ s),(K c).pivotFee A c t (gainHighLabelOfCut h τ s e))+DF c) ∧
      (∀ c,DF c≤gainRowDeletionEnvelope ed h τ σ p t) ∧
      (∀ c e,(K c).keep e → lowInterference ed h τ t e.1≤σ*τ) ∧
      (∀ c e,(K c).cat.isLeaf e → (K c).keep e → (K c).cat.creditData.active
        (gainHighProject (priceHigh h τ Finset.univ) t) (A.gainHighLabel c e) →
        (K c).cover e∈gainHighProject (priceHigh h τ Finset.univ) t ∧ (K c).cat.leaf e∈ed ((K c).cover e).1) := by
  classical
  intro H ed' x' sample keep exceptional hF
  let B (c : E→Option V) := gainReservedCatalogue ed' (A.gainHighLabel c) x' (sample s) v₀
    (gain_feasible_high_subtype x H hx) (A.gainHighLabel_partition c)
    (fun e=>hmin e.1) (fun _ _ hk=>Subtype.ext (hi hk))
  let C (c : E→Option V) := (hF c).choose
  let K (c : E→Option V) : GainDirtyCostRow A c := ⟨B c,keep t,C c t⟩
  let DF (c : E→Option V) := ∑ j : {z // z∈(B c).stars},(B c).gainLiveDropFee x' (keep t) (sample t) j
  have HK : keep t=(fun e=>gainLowCost ed h H t e.1≤σ*τ) := by funext e; simp [keep,htb]
  have HE : exceptional t=false := by simp [exceptional,htb]
  refine ⟨K,DF,?_,?_,?_,?_⟩
  · intro c
    have HC := (hF c).choose_spec.2
    change F c=(∑ e∈sample t,gainRobustOrdinary ed' (fun e=>A.kept c e.1) e)+
      (B c).gainIndexedAdaptiveRemainder x' sample keep exceptional (C c) t at HC
    have HR := gain_reserved_row_decomposition x' (sample s) v₀
      (gain_feasible_high_subtype x H hx) (A.gainHighLabel_partition c)
      (fun e=>hmin e.1) (fun _ _ hk=>Subtype.ext (hi hk))
      sample keep exceptional (C c) t HE
    change (B c).gainIndexedAdaptiveRemainder x' sample keep exceptional (C c) t=
      DF c + ∑ f∈sample s,(B c).gainPivotResidual (keep t) (sample t) (C c t) f at HR
    rw [HC,HR]
    unfold sample
    rw [gain_price_high_sum_projection,gain_price_high_sum_projection]
    change (∑ e : ↥(priceHigh h τ t),gainRobustOrdinary ed (A.kept c) e.1)+
      (DF c + ∑ e : ↥(priceHigh h τ s),(K c).pivotFee A c t (gainHighLabelOfCut h τ s e))=_
    ring
  · intro c
    unfold DF
    rw [HK]
    exact gain_one_row_deletion_envelope ed h x τ σ p t hp hw (B c)
  · intro c e he
    change t∉bad ∧ gainLowCost ed h H t e.1≤σ*τ at he
    rw [← gain_low_cost_eq_interference]
    exact he.2
  · intro c e
    exact (hF c).choose_spec.1 e

#print axioms gain_shared_good_row_data
end
end FKS
