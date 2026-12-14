import Suite.FKSGroupGainHighAggregate

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E K : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] [DecidableEq K]

/-- Finite conditional averaging of partition choices, performed
separately after the first original draw. No joint tie choice is
assumed to depend on the second draw. -/
theorem gain_lower_choose_average
    (ed : E→Finset V) (H : Finset E) (x y : E→ℝ) (p : Finset E→ℝ)
    (ω : ℝ) (choices : Finset E→Finset K) (cost : Finset E→K→Finset E→ℝ)
    (hp : Law ed p) (hr : ∀ e∈H,1≤(ed e).card)
    (hω0 : 0≤ω) (hω : ω≤1/10^28)
    (hy : ∀ e∈H,0≤y e) (hEnv : ∀ e∈H,marginal p e≤(1+ω)*y e)
    (hw : ∀ e∈H,edgeMass ed x e=min (y e) (marginal p e))
    (hne : ∀ s,0<p s→(choices s).Nonempty)
    (hSide : ∀ s,0<p s→∀ k∈choices s,
      let ed' (e : {e : E // e∈H}) := ed e.1
      let x' (e : {e : E // e∈H}) := x e.1
      let w := edgeMass ed x
      budgetSurplus ed' x'+gainTotalStaticReserve ed' (edgeMass ed' x')≤
        (((gainHighProject H s).card:ℝ)-(∑ e∈H,w e))/3+
          (∑ t,p t*cost s k t)+29*gainClipD ed H (marginal p) w) :
    let ed' (e : {e : E // e∈H}) := ed e.1
    let q := pushWeights (gainHighProject H) p
    let C (s t : Finset E) := (∑ j∈choices s,cost s j t)/((choices s).card:ℝ)
    2*gainHighEnergy ed H (marginal p)-
      120*gainClipD ed H (marginal p) (edgeMass ed x)≤
      (∑ s,p s*(∑ t,p t*(C s t+C t s)))-gainSampledStaticReserve ed' q := by
  classical
  dsimp only
  let C (s t : Finset E) := (∑ j∈choices s,cost s j t)/((choices s).card:ℝ)
  let ed' (e : {e : E // e∈H}) := ed e.1
  let x' (e : {e : E // e∈H}) := x e.1
  let D := gainClipD ed H (marginal p) (edgeMass ed x)
  let L := budgetSurplus ed' x'+gainTotalStaticReserve ed' (edgeMass ed' x')
  let B (s : Finset E) := (((gainHighProject H s).card:ℝ)-(∑ e∈H,edgeMass ed x e))/3
  have HS (s : Finset E) (hs : 0<p s) :
      L≤B s+(∑ t,p t*C s t)+29*D := by
    have hpos : (0:ℝ)<(choices s).card := by exact_mod_cast (hne s hs).card_pos
    have H := Finset.sum_le_sum (s := choices s) (fun k hk =>
      show L-B s-29*D≤∑ t,p t*cost s k t from by
        have H := hSide s hs k hk
        dsimp only at H
        change L≤B s+(∑ t,p t*cost s k t)+29*D at H
        linarith only [H])
    simp only [Finset.sum_const,nsmul_eq_mul] at H
    have HI : L-B s-29*D≤(∑ k∈choices s,∑ t,p t*cost s k t)/((choices s).card:ℝ) := (le_div_iff₀ hpos).mpr (by
      linarith only [H])
    rw [Finset.sum_comm] at HI
    simp only [← Finset.mul_sum] at HI
    rw [Finset.sum_div] at HI
    simp only [mul_div_assoc] at HI
    change L-B s-29*D≤∑ t,p t*C s t at HI
    linarith only [HI]
  have HM := gain_high_cut_two_orientation_comparison ed H x y p ω C C hp hr
    hω0 hω hy hEnv hw (fun s hs k => by cases k <;> exact HS s hs)
  dsimp only at HM
  have Hu : (∑ s,p s*(∑ t,p t*C s t))=∑ s,p s*(∑ t,p t*C t s) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  change _≤(∑ s,p s*(∑ t,p t*(C s t+C t s)))-_
  simp only [mul_add,Finset.sum_add_distrib] at HM ⊢
  rwa [← Hu]

#print axioms gain_lower_choose_average
end
end FKS
