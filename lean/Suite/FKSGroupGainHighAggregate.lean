import Suite.FKSGroupGainSampleAggregate
import Suite.FKSGroupGainHighEnergyProject
import Suite.FKSGroupGainFiberDouble

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Actual high-cut comparison with costs allowed to depend on the
entire original matchings. Low labels can affect each fee and
activation; only the fixed clipped capacity calculation is projected. -/
theorem gain_high_cut_two_orientation_comparison
    (ed : E→Finset V) (H : Finset E) (x y : E→ℝ) (p : Finset E→ℝ)
    (ω : ℝ) (cost₁ cost₂ : Finset E→Finset E→ℝ)
    (hp : Law ed p) (hr : ∀ e∈H,1≤(ed e).card)
    (hω0 : 0≤ω) (hω : ω≤1/10^28)
    (hy : ∀ e∈H,0≤y e) (hEnv : ∀ e∈H,marginal p e≤(1+ω)*y e)
    (hw : ∀ e∈H,edgeMass ed x e=min (y e) (marginal p e))
    (hSide : ∀ s,0<p s→∀ k : Bool,
      let ed' (e : {e : E // e∈H}) := ed e.1
      let x' (e : {e : E // e∈H}) := x e.1
      let w := edgeMass ed x
      budgetSurplus ed' x'+gainTotalStaticReserve ed' (edgeMass ed' x')≤
        (((gainHighProject H s).card:ℝ)-(∑ e∈H,w e))/3+
          (∑ t,p t*(if k then cost₁ s t else cost₂ s t))+
            29*gainClipD ed H (marginal p) w) :
    let ed' (e : {e : E // e∈H}) := ed e.1
    let q := pushWeights (gainHighProject H) p
    2*gainHighEnergy ed H (marginal p)-
      120*gainClipD ed H (marginal p) (edgeMass ed x)≤
      (∑ s,p s*(∑ t,p t*(cost₁ s t+cost₂ s t)))-gainSampledStaticReserve ed' q := by
  classical
  dsimp only
  let ed' (e : {e : E // e∈H}) := ed e.1
  let x' (e : {e : E // e∈H}) := x e.1
  let y' (e : {e : E // e∈H}) := y e.1
  let m := gainHighProject H
  let q := pushWeights m p
  let A := gainDoubleFiberAverage m p cost₁
  let B := gainDoubleFiberAverage m p cost₂
  have hQ := gain_high_projection_law ed H p hp
  dsimp only at hQ
  have hM (e : {e : E // e∈H}) : marginal q e=marginal p e.1 := hQ.2 e
  have hf : marginal q=(fun e : {e : E // e∈H} => marginal p e.1) := funext hM
  have project := gain_high_projection_energy_D ed H (marginal p) (edgeMass ed x)
  dsimp only at project
  have hE : gainHighEnergy ed' Finset.univ (marginal q)=gainHighEnergy ed H (marginal p) := by
    rw [hf]
    exact project.1
  have hD : gainClipD ed' Finset.univ (marginal q) (edgeMass ed' x')=
      gainClipD ed H (marginal p) (edgeMass ed x) := by
    rw [hf]
    exact project.2
  have hmass : (∑ e,edgeMass ed' x' e)=∑ e∈H,edgeMass ed x e := by
    exact (Finset.sum_subtype H (p := fun e : E => e∈H) (fun _ => Iff.rfl) (edgeMass ed x)).symm
  have HA := gain_clipped_two_orientation_aggregate ed' x' y' q ω A B hQ.1
    (fun e => hr e.1 e.2) hω0 hω (fun e => hy e.1 e.2)
    (fun e => (hM e).trans_le (hEnv e.1 e.2))
    (fun e => by rw [hM]; exact hw e.1 e.2)
  have HX : ∀ s,0<q s→∀ k : Bool,
      budgetSurplus ed' x'+gainTotalStaticReserve ed' (edgeMass ed' x')≤
        ((s.card:ℝ)-(∑ e,edgeMass ed' x' e))/3+
          (∑ t,q t*(if k then A s t else B s t))+
            29*gainClipD ed' Finset.univ (marginal q) (edgeMass ed' x') := by
    intro s hs k
    rw [hmass,hD]
    let L (s : Finset {e : E // e∈H}) : ℝ :=
      budgetSurplus ed' x'+gainTotalStaticReserve ed' (edgeMass ed' x')-
        ((s.card:ℝ)-(∑ e∈H,edgeMass ed x e))/3-
        29*gainClipD ed H (marginal p) (edgeMass ed x)
    cases k
    · simp only [Bool.false_eq_true,if_false]
      change _≤_+(∑ t,pushWeights m p t*gainDoubleFiberAverage m p cost₂ s t)+_
      rw [gain_doubleFiberAverage_row m p cost₂ hp.1]
      have HH := gain_fiberAverage_lower_balance m p (fun i => ∑ j,p j*cost₂ i j) L hp.1
        (fun i hi => by have HH := hSide i hi false; dsimp [L] at HH ⊢; linarith only [HH]) s hs
      unfold L at HH
      linarith only [HH]
    · simp only [if_true]
      change _≤_+(∑ t,pushWeights m p t*gainDoubleFiberAverage m p cost₁ s t)+_
      rw [gain_doubleFiberAverage_row m p cost₁ hp.1]
      have HH := gain_fiberAverage_lower_balance m p (fun i => ∑ j,p j*cost₁ i j) L hp.1
        (fun i hi => by have HH := hSide i hi true; dsimp [L] at HH ⊢; linarith only [HH]) s hs
      unfold L at HH
      linarith only [HH]
  specialize HA HX
  rw [hE,hD] at HA
  have Hcost (a : Finset E→Finset E→ℝ) :
      (∑ s,∑ t,q s*q t*gainDoubleFiberAverage m p a s t)=∑ s,p s*(∑ t,p t*a s t) := by
    simpa only [Finset.mul_sum,mul_assoc] using gain_doubleFiberAverage_expectation m p a hp.1
  have HC : (∑ s,∑ t,q s*q t*(A s t+B s t)) =
      ∑ s,p s*(∑ t,p t*(cost₁ s t+cost₂ s t)) := by
    simp only [mul_add,Finset.sum_add_distrib,A,B]
    rw [Hcost,Hcost]
  change _≤(∑ s,∑ t,q s*q t*(A s t+B s t))-_ at HA
  rw [HC] at HA
  exact HA

#print axioms gain_high_cut_two_orientation_comparison
end
end FKS
