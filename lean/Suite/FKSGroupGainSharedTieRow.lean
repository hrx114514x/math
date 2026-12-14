import Suite.FKSGroupGainSideWithCover
import Suite.FKSGroupGainChoiceAverage
import Suite.FKSGroupGainExceptionalFirst
import Suite.FKSGroupGainRobustTieMean

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Shared rows for lower/upper comparison. Each original first draw
uses its true original uniform tie tuples, independent of the next
original matching; the exact geometric cover validity is retained. -/
theorem gain_actual_shared_tie_rows
    (ed : E→Finset V) (h x y : E→ℝ) (p : Finset E→ℝ) (bad : Finset (Finset E))
    (τ σ ℓ ω : ℝ) (v₀ : V)
    (hp : Law ed p) (hx : Feasible ed x) (hmin : ∀ e,2  ≤  (ed e).card)
    (hi : Function.Injective ed) (hω0 : 0  ≤  ω) (hω : ω  ≤  1/10^28)
    (hX : ∀ e∈priceHigh h τ Finset.univ,
      0  ≤  y e ∧ marginal p e  ≤  (1+ω)*y e ∧ edgeMass ed x e=min (y e) (marginal p e))
    (hNear : ∀ t,0<p t → t∉bad → GainLocalInsertBound ed h
      (priceHigh h τ Finset.univ) t (σ*τ))
    (draw : ∀ t,0<p t → t∉bad → TolerantSamplingDraw ed h t τ σ ℓ) :
    let H := priceHigh h τ Finset.univ
    let ed' (e : {e : E // e∈H}) := ed e.1
    let x' (e : {e : E // e∈H}) := x e.1
    let sample := gainHighProject H
    let q := pushWeights sample p
    let keep (t : Finset E) (e : {e : E // e∈H}) := t∉bad ∧ gainLowCost ed h H t e.1 ≤ σ*τ
    let exceptional (t : Finset E) := decide (t∈bad)
    ∃ choices : Finset E→Finset (E→Option V), ∃ row : Finset E→(E→Option V)→Finset E→ℝ,
      (∀ s,(choices s).Nonempty) ∧
      (∀ s,0<p s → s∈bad → ∀ c t,row s c t=∑ e∈sample t,(1/3+linearSurcharge ed' e)) ∧
      (∀ s (hs : 0<p s) (hsb : s∉bad),
        let A := draw s hs hsb
        choices s=A.gainAllTieChoices ∧ ∀ c,
        let R (e : {e : E // e∈H}) := A.kept c e.1
        let B := gainReservedCatalogue ed' (A.gainHighLabel c) x' (sample s) v₀
          (gain_feasible_high_subtype x H hx) (A.gainHighLabel_partition c)
          (fun e => hmin e.1) (fun _ _ hk => Subtype.ext (hi hk))
        ∃ cover : Finset E→{e : E // e∈H}→{e : E // e∈H},
          (∀ t,0<p t → ∀ e,B.isLeaf e → keep t e → B.creditData.active (sample t) (A.gainHighLabel c e) →
            cover t e∈sample t ∧ B.leaf e∈ed' (cover t e)) ∧
          ∀ t,row s c t=(∑ e∈sample t,gainRobustOrdinary ed' R e)+
            B.gainIndexedAdaptiveRemainder x' sample keep exceptional cover t) ∧
      let C (s t : Finset E) := (∑ c∈choices s,row s c t)/((choices s).card:ℝ)
      2*gainHighEnergy ed H (marginal p)-
       120*gainClipD ed H (marginal p) (edgeMass ed x) ≤ 
        (∑ s,p s*(∑ t,p t*(C s t+C t s)))-gainSampledStaticReserve ed' q := by
  classical
  dsimp only
  let H := priceHigh h τ Finset.univ
  let ed' (e : {e : E // e∈H}) := ed e.1
  let x' (e : {e : E // e∈H}) := x e.1
  let sample := gainHighProject H
  let q := pushWeights sample p
  let Keep (t : Finset E) (e : {e : E // e∈H}) := t∉bad ∧ gainLowCost ed h H t e.1 ≤ σ*τ
  let exceptional (t : Finset E) := decide (t∈bad)
  let D := gainClipD ed H (marginal p) (edgeMass ed x)
  have hW (e : E) (he : e∈H) : edgeMass ed x e ≤ marginal p e :=
    (hX e he).2.2.trans_le (min_le_right _ _)
  let choices (s : Finset E) : Finset (E→Option V) :=
    if hs : 0<p s then if hsb : s∉bad then (draw s hs hsb).gainAllTieChoices else {fun _=>none}
    else {fun _=>none}
  let row (s : Finset E) (c : E→Option V) (t : Finset E) :=
    if hs : 0<p s then
      if hsb : s∉bad then
        let A := draw s hs hsb
        let B := gainReservedCatalogue ed' (A.gainHighLabel c) x' (sample s) v₀
          (gain_feasible_high_subtype x H hx) (A.gainHighLabel_partition c)
          (fun e => hmin e.1) (fun _ _ hk => Subtype.ext (hi hk))
        let cover := (A.gain_robust_projected_one_side_with_cover c x p bad v₀ hx hp hmin hi hW hNear).choose
        (∑ e∈sample t,gainRobustOrdinary ed' (fun e => A.kept c e.1) e)+
          B.gainIndexedAdaptiveRemainder x' sample Keep exceptional cover t
      else ∑ e∈sample t,(1/3+linearSurcharge ed' e)
    else 0
  have hn (s : Finset E) : (choices s).Nonempty := by
    unfold choices
    split
    · split
      · exact TolerantSamplingDraw.gainAllTieChoices_nonempty _
      · simp
    · simp
  refine ⟨choices,row,hn,?_,?_,?_⟩
  · intro s hs hsb c t
    simp only [row,dif_pos hs,dif_neg (not_not_intro hsb),sample,ed',H]
  · intro s hs hsb
    refine ⟨by unfold choices; rw [dif_pos hs,dif_pos hsb],?_⟩
    intro c
    let A := draw s hs hsb
    let E := A.gain_robust_projected_one_side_with_cover c x p bad v₀ hx hp hmin hi hW hNear
    refine ⟨E.choose,E.choose_spec.1,?_⟩
    intro t
    unfold row
    rw [dif_pos hs,dif_pos hsb]
  have hQ := gain_high_projection_law ed H p hp
  dsimp only at hQ
  have HD := (gain_high_projection_energy_D ed H (marginal p) (edgeMass ed x)).2
  have hz : ∀ e,0 ≤ marginal p e := by
    intro e
    unfold marginal
    exact Finset.sum_nonneg (fun s _ => by split <;> simp [hp.1])
  have hD : 0 ≤ D := by
    unfold D gainClipD
    apply Finset.sum_nonneg
    intro e he
    apply mul_nonneg (sub_nonneg.mpr (hW e he))
    have H := gainBlockerLoad_nonneg ed H (marginal p) (fun f _ => hz f) e
    linarith only [H]
  have Hside (s : Finset E) (hs : 0<p s) (c : E→Option V) :
      budgetSurplus ed' x'+gainTotalStaticReserve ed' (edgeMass ed' x') ≤ 
        (((sample s).card:ℝ)-(∑ e∈H,edgeMass ed x e))/3+
          (∑ t,p t*row s c t)+29*D := by
    by_cases hb : s∉bad
    · simp only [row,dif_pos hs,dif_pos hb]
      exact (draw s hs hb).gain_robust_projected_one_side_with_cover c x p bad v₀ hx hp hmin hi hW hNear |>.choose_spec.2
    · have HF := gain_indexed_exceptional_first_partition ed' x' (sample s) sample p
        (fun e => hmin e.1) (gain_feasible_high_subtype x H hx) hp.1
        (fun e => (hW e.1 e.2).trans_eq (hQ.2 e).symm)
      dsimp only at HF
      have HM : (∑ e,edgeMass ed' x' e)=∑ e∈H,edgeMass ed x e :=
        (Finset.sum_subtype H (p := fun e : E => e∈H) (fun _ => Iff.rfl) (edgeMass ed x)).symm
      have hq : marginal q=(fun e : {e : E // e∈H} => marginal p e.1) := funext hQ.2
      change gainClipD ed' Finset.univ (fun e => marginal p e.1) (edgeMass ed' x')=D at HD
      change _ ≤ _+3*gainClipD ed' Finset.univ (marginal q) (edgeMass ed' x') at HF
      rw [HM,hq,HD] at HF
      simp only [row,dif_pos hs,dif_neg hb]
      linarith only [HF,hD]
  exact gain_lower_choose_average ed H x y p ω choices row hp
    (fun e _ => (by decide : 1 ≤ 2).trans (hmin e)) hω0 hω
    (fun e he => (hX e he).1) (fun e he => (hX e he).2.1) (fun e he => (hX e he).2.2)
    (fun s _=>hn s) (fun s hs c _=>Hside s hs c)

#print axioms gain_actual_shared_tie_rows
end
end FKS
