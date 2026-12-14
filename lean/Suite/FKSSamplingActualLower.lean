import Suite.FKSGroupGainActualLowerComparison
import Suite.FKSSamplingActualMoveList
import Suite.FKSSamplingTolerantAssignment

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def actualSamplingDemand (ed : E→Finset V) (P : Finset E→ℝ) (e : E) : ℝ :=
  rankFactor (ed e).card*marginal P e

theorem sampling_demand_feasible (ed : E→Finset V) (P : Finset E→ℝ) (x : E→ℝ)
    (hx : Feasible ed x) (hp : ∀ m,0≤P m)
    (hr : ∀ e,1≤(ed e).card) (hMarg : ∀ e,marginal P e≤edgeMass ed x e) :
    Feasible ed (actualSamplingDemand ed P) := by
  constructor
  · intro e
    apply mul_nonneg (rankFactor_pos (hr e)).le
    unfold marginal
    exact Finset.sum_nonneg (fun m _=>by split <;> simp [hp])
  · intro v
    apply le_trans _ (hx.2 v)
    apply Finset.sum_le_sum
    intro e _
    have H := mul_le_mul_of_nonneg_left (hMarg e) (rankFactor_pos (hr e)).le
    rw [show rankFactor (ed e).card*edgeMass ed x e=x e by
      unfold edgeMass discount
      field_simp [(rankFactor_pos (hr e)).ne']] at H
    exact H

theorem sampling_demand_exact (ed : E→Finset V) (P : Finset E→ℝ)
    (hr : ∀ e,1≤(ed e).card) : edgeMass ed (actualSamplingDemand ed P)=marginal P := by
  funext e
  unfold edgeMass discount actualSamplingDemand
  field_simp [(rankFactor_pos (hr e)).ne']

def samplingTolerantDrawFromTests (ed : E→Finset V) (h : E→ℝ) (τ σ ℓ : ℝ)
    (P : Finset E→ℝ) (Bad : Finset E→Prop) (hτ : 0<τ) (hσ : 0<σ) (hσ' : σ≤1/1000)
    (hℓ0 : 0≤ℓ) (hℓ : ℓ≤1/50) (hne : ∀ e,(ed e).Nonempty) (hh : ∀ e,0≤h e)
    (hTest : SamplingTests ed h P Bad τ (σ*τ))
    (s : Finset E) (hs : 0<P s) (hb : ¬Bad s) : TolerantSamplingDraw ed h s τ σ ℓ :=
  ⟨priceHigh h τ Finset.univ,hτ,hσ,hσ',hℓ0,hℓ,hne,hh,
    fun _ he=>(Finset.mem_filter.mp he).2,
    fun U hU hc hM=>hTest.insert s hs hb U hc hM (fun e he=>(Finset.mem_filter.mp (hU he)).2)⟩

/-- The actual unperturbed sampling lower comparison, obtained on the
mass-scaled feasible input; the gain correction is exactly zero.
The cost is tied to the preselected partition and sampled cover rows. -/
theorem sampling_actual_lower_comparison (ed : E→Finset V) (h x : E→ℝ)
    (P : Finset E→ℝ) (Bad : Finset E→Prop) (τ σ ℓ : ℝ) (v₀ : V)
    (c : Finset E→E→Option V) (hP : Law ed P) (hx : Feasible ed x)
    (hr : ∀ e,2≤(ed e).card) (hInj : Function.Injective ed)
    (hMarg : ∀ e,marginal P e≤edgeMass ed x e)
    (hτ : 0<τ) (hσ : 0<σ) (hσ' : σ≤1/1000) (hℓ0 : 0≤ℓ) (hℓ : ℓ≤1/50)
    (hne : ∀ e,(ed e).Nonempty) (hh : ∀ e,0≤h e)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    let H := priceHigh h τ Finset.univ
    let ed' (e : {e : E // e∈H}) := ed e.1
    let demand := actualSamplingDemand ed P
    let x' (e : {e : E // e∈H}) := demand e.1
    let sample := gainHighProject H
    let q := pushWeights sample P
    let exceptional (t : Finset E) := decide (t∈(Finset.univ.filter Bad : Finset (Finset E)))
    let keep (t : Finset E) (e : {e : E // e∈H}) :=
      t∉(Finset.univ.filter Bad : Finset (Finset E)) ∧ gainLowCost ed h H t e.1≤σ*τ
    let draw (s : Finset E) (hs : 0<P s) (hb : s∉(Finset.univ.filter Bad : Finset (Finset E))) :=
      samplingTolerantDrawFromTests ed h τ σ ℓ P Bad hτ hσ hσ' hℓ0 hℓ hne hh hTest s hs
        (fun J=>hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,J⟩))
    let hd : Feasible ed demand := sampling_demand_feasible ed P x hx hP.1 (fun e=>(by decide : 1≤2).trans (hr e)) hMarg
    ∃ cost : Finset E→Finset E→ℝ,
      (∀ s,0<P s→Bad s→∀ t,cost s t=∑ e∈sample t,(1/3+linearSurcharge ed' e)) ∧
      (∀ s (hs : 0<P s) (hb : s∉(Finset.univ.filter Bad : Finset (Finset E))),
        let A := draw s hs hb
        let R (e : {e : E // e∈H}) := A.kept (c s) e.1
        let B := gainReservedCatalogue ed' (A.gainHighLabel (c s)) x' (sample s) v₀
          (gain_feasible_high_subtype demand H hd) (A.gainHighLabel_partition (c s))
          (fun e=>hr e.1) (fun _ _ hk=>Subtype.ext (hInj hk))
        ∃ cover : Finset E→{e : E // e∈H}→{e : E // e∈H},
          ∀ t,cost s t=(∑ e∈sample t,gainRobustOrdinary ed' R e)+
            B.gainIndexedAdaptiveRemainder x' sample keep exceptional cover t) ∧
      2*gainHighEnergy ed H (marginal P)≤
        (∑ s,P s*(∑ t,P t*(cost s t+cost t s)))-gainSampledStaticReserve ed' q := by
  dsimp only
  let H := priceHigh h τ Finset.univ
  let B := Finset.univ.filter Bad
  let d := actualSamplingDemand ed P
  let draw (s : Finset E) (hs : 0<P s) (hb : s∉B) :=
    samplingTolerantDrawFromTests ed h τ σ ℓ P Bad hτ hσ hσ' hℓ0 hℓ hne hh hTest s hs
      (fun J=>hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,J⟩))
  have hd : Feasible ed d :=
    sampling_demand_feasible ed P x hx hP.1 (fun e=>(by decide : 1≤2).trans (hr e)) hMarg
  have hD : edgeMass ed d=marginal P :=
    sampling_demand_exact ed P (fun e=>(by decide : 1≤2).trans (hr e))
  have hZ (e : E) : 0≤marginal P e := by
    unfold marginal
    exact Finset.sum_nonneg (fun m _=>by split <;> simp [hP.1])
  have hX (e : E) (_ : e∈H) : 0≤marginal P e ∧
      marginal P e≤(1+(0:ℝ))*marginal P e ∧ edgeMass ed d e=min (marginal P e) (marginal P e) := by
    simp [hD,hZ]
  have hNear (s : Finset E) (hs : 0<P s) (hb : s∉B) : GainLocalInsertBound ed h H s (σ*τ) := by
    intro U hU hC hM
    exact hTest.insert s hs (fun J=>hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,J⟩)) U
      (hC.trans (by decide)) hM (fun e he=>(Finset.mem_filter.mp (hU he)).2)
  obtain ⟨cost,hBad,hrw,hFinal⟩ := gain_actual_lower_comparison ed h d (marginal P) P B τ σ ℓ 0
    v₀ c hP hd hr hInj le_rfl (by norm_num) hX hNear draw
  refine ⟨cost,?_,hrw,?_⟩
  · exact fun s hs hb=>hBad s hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
  · simpa only [hD,gainClipD,sub_self,zero_mul,Finset.sum_const_zero,mul_zero,sub_zero] using hFinal

#print axioms sampling_demand_exact
#print axioms sampling_actual_lower_comparison
end
end FKS
