import Suite.FKSGroupGainIndexedComparison
import Suite.FKSGroupGainProjectedPartition
import Suite.FKSGroupGainProjectedLeaf
import Suite.FKSGroupGainHighEnergyProject

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s : Finset E} {τ σ ℓ : ℝ}

theorem gain_feasible_high_subtype (x : E→ℝ) (H : Finset E) (hx : Feasible ed x) :
    Feasible (fun e : {e : E // e∈H} => ed e.1) (fun e => x e.1) := by
  classical
  exact ⟨fun e => hx.1 e.1,fun v => by
    have Hcap := hx.2 v
    simp only [Finset.sum_filter] at Hcap ⊢
    have HE : (∑ e : {e : E // e∈H},if v∈ed e.1 then x e.1 else 0)=
        ∑ e∈H,if v∈ed e then x e else 0 :=
      (Finset.sum_subtype H (fun _ => Iff.rfl) (fun e => if v∈ed e then x e else 0)).symm
    rw [HE]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
      (fun e _ _ => by split <;> simp [hx.1 e])).trans Hcap⟩

/-- Actual lower clipped comparison on an original nonexceptional
first matching. The real robust partition is projected to high
labels. All second outcomes remain original, so actual low blockers
select the deleted labels and exceptional draws never supply covers. -/
theorem TolerantSamplingDraw.gain_robust_projected_one_side
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (x : E→ℝ) (p : Finset E→ℝ) (bad : Finset (Finset E)) (v₀ : V)
    (hx : Feasible ed x) (hp : Law ed p) (hmin : ∀ e,2≤(ed e).card)
    (hi : Function.Injective ed)
    (hw : ∀ e∈priceHigh h τ Finset.univ,edgeMass ed x e≤marginal p e)
    (hNear : ∀ t,0<p t→t∉bad→ GainLocalInsertBound ed h
      (priceHigh h τ Finset.univ) t (σ*τ)) :
    let H := priceHigh h τ Finset.univ
    let ed' (e : {e : E // e∈H}) := ed e.1
    let x' (e : {e : E // e∈H}) := x e.1
    let R (e : {e : E // e∈H}) := A.kept c e.1
    let sample := gainHighProject H
    let B := gainReservedCatalogue ed' (A.gainHighLabel c) x' (sample s) v₀
      (gain_feasible_high_subtype x H hx)
      (A.gainHighLabel_partition c) (fun e => hmin e.1) (fun _ _ hk => Subtype.ext (hi hk))
    let keep (t : Finset E) (e : {e : E // e∈H}) := t∉bad ∧ gainLowCost ed h H t e.1≤σ*τ
    let exceptional (t : Finset E) := decide (t∈bad)
    ∃ cover : Finset E→{e : E // e∈H}→{e : E // e∈H},
      budgetSurplus ed' x'+gainTotalStaticReserve ed' (edgeMass ed' x')≤
        (((sample s).card:ℝ)-(∑ e∈H,edgeMass ed x e))/3+
        (∑ t,p t*((∑ e∈sample t,gainRobustOrdinary ed' R e)+
          B.gainIndexedAdaptiveRemainder x' sample keep exceptional cover t))+
        29*gainClipD ed H (marginal p) (edgeMass ed x) := by
  classical
  dsimp only
  let H := priceHigh h τ Finset.univ
  let ed' (e : {e : E // e∈H}) := ed e.1
  let x' (e : {e : E // e∈H}) := x e.1
  let R (e : {e : E // e∈H}) := A.kept c e.1
  let sample := gainHighProject H
  have hx' : Feasible ed' x' := gain_feasible_high_subtype x H hx
  let B := gainReservedCatalogue ed' (A.gainHighLabel c) x' (sample s) v₀
    hx' (A.gainHighLabel_partition c) (fun e => hmin e.1) (fun _ _ hk => Subtype.ext (hi hk))
  let keep (t : Finset E) (e : {e : E // e∈H}) := t∉bad ∧ gainLowCost ed h H t e.1≤σ*τ
  let exceptional (t : Finset E) := decide (t∈bad)
  let cover (t : Finset E) (e : {e : E // e∈H}) :=
    if h : ∃ f∈sample t,B.leaf e∈ed' f then h.choose else e
  refine ⟨cover,?_⟩
  have hCover (t : Finset E) (ht : 0<p t) (e : {e : E // e∈H}) (he : B.isLeaf e)
      (hk : keep t e) (ha : B.creditData.active (sample t) (A.gainHighLabel c e)) :
      cover t e∈sample t ∧ B.leaf e∈ed' (cover t e) := by
    have Hprice : σ*τ+σ*τ<h e.1 := by
      have H1 : τ≤h e.1 := (Finset.mem_filter.mp e.2).2
      have H2 := mul_le_mul_of_nonneg_right A.σsmall A.τpos.le
      nlinarith only [H1,H2,A.τpos]
    obtain ⟨f,hf,_⟩ := gain_projected_clean_leaf_cover ed h H t (σ*τ)
      (A.gainHighLabel c) B e he ha hk.2 Hprice A.inhabitedEdges (hp.2.2 t ht) (hNear t ht hk.1)
    have HH : ∃ f∈sample t,B.leaf e∈ed' f := ⟨f,hf⟩
    unfold cover
    rw [dif_pos HH]
    exact HH.choose_spec
  have hQ := gain_high_projection_law ed H p hp
  dsimp only at hQ
  have HT := gain_clipped_indexed_adaptive_partition_comparison ed' (A.gainHighLabel c) x'
    (sample s) v₀ R sample p keep exceptional cover (fun e => hmin e.1)
    hx' hp.1 hQ.1 (fun t ht => gainHighProject_matching ed H t (hp.2.2 t ht))
    (fun e => (hw e.1 e.2).trans_eq (hQ.2 e).symm)
    (A.gainHighLabel_kept c) (A.gainHighLabel_unkept c)
    (A.gainHighLabel_partition c) (fun _ _ hk => Subtype.ext (hi hk)) hCover
  dsimp only at HT
  have HM : (∑ e,edgeMass ed' x' e)=∑ e∈H,edgeMass ed x e :=
    (Finset.sum_subtype H (p := fun e : E => e∈H) (fun _ => Iff.rfl) (edgeMass ed x)).symm
  have HD := (gain_high_projection_energy_D ed H (marginal p) (edgeMass ed x)).2
  have hq : marginal (pushWeights sample p)=(fun e : {e : E // e∈H} => marginal p e.1) :=
    funext hQ.2
  rw [HM,hq] at HT
  change gainClipD ed' Finset.univ (fun e => marginal p e.1) (edgeMass ed' x')=_ at HD
  rw [HD] at HT
  exact HT

#print axioms TolerantSamplingDraw.gain_robust_projected_one_side
end
end FKS
