import Suite.FKSGroupGainPartitionReserve
import Suite.FKSGroupGainPivotClip
import Suite.FKSRetainBudgetGlobal

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainTotalStaticReserve (ed : E→Finset V) (w : E→ℝ) : ℝ :=
  ∑ e,∑ f,if 1≤overlap ed e f then gainStaticPairTerm ed w e f else 0

def gainSampledStaticReserve (ed : E→Finset V) (p : Finset E→ℝ) : ℝ :=
  ∑ s,∑ t,p s*p t*(∑ e∈s,∑ f∈t,(99/100)*
    gainLinkReserve ed Finset.univ (fun e f => gainStaticRankReserve (ed e).card (ed f).card) e f)

theorem gainTotalStaticReserve_pays_sampled (ed : E→Finset V) (p : Finset E→ℝ)
    (y : E→ℝ) (ω : ℝ) (hp : Law ed p) (hr : ∀ e,1≤(ed e).card)
    (hω0 : 0≤ω) (hω : ω≤1/10^28)
    (hy : ∀ e,0≤y e) (hEnv : ∀ e,marginal p e≤(1+ω)*y e) :
    gainSampledStaticReserve ed p≤2*gainTotalStaticReserve ed (fun e => min (y e) (marginal p e)) := by
  classical
  let r (e f : E) := gainStaticRankReserve (ed e).card (ed f).card
  let w (e : E) := min (y e) (marginal p e)
  have HB := gain_sampled_reserve_covered ed Finset.univ r p hp y ω hω0 hω
    (fun e f => gainStaticRankReserve_nonneg (hr e) (hr f)) (fun e _ => hy e) (fun e _ => hEnv e)
  change gainSampledStaticReserve ed p≤_ at HB
  apply HB.trans_eq
  unfold gainTotalStaticReserve
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  have HM : 1≤overlap ed e f ↔ ¬Disjoint (ed e) (ed f) := by
    rw [Finset.not_disjoint_iff_nonempty_inter]
    unfold overlap
    exact_mod_cast (Finset.card_pos : 1≤(ed e∩ed f).card ↔ (ed e∩ed f).Nonempty)
  unfold gainLinkReserve
  simp only [Finset.mem_univ,true_and,HM]
  change (w e*w f)*(if e≠f ∧ ¬Disjoint (ed e) (ed f) then r e f else 0)=_
  by_cases Hd : ¬Disjoint (ed e) (ed f)
  · rw [if_pos Hd]
    by_cases He : e=f
    · subst f
      rw [gainStaticPairTerm_diag ed w e (Finset.card_pos.mp (hr e))]
      simp
    · rw [if_pos ⟨He,Hd⟩]
      unfold gainStaticPairTerm r
      ring
  · simp [Hd]

theorem gain_budgetSurplus_eq_univ_energy (ed : E→Finset V) (x : E→ℝ) :
    budgetSurplus ed x = gainHighEnergy ed Finset.univ (edgeMass ed x) := by
  rw [budgetSurplus_eq_closed]
  rfl

/-- Actual matching-law expectation of a clipped two-orientation
account. The premise is a one-orientation local-partition lower bound;
the baseline, sampled reserve and energy recompensation are derived. -/
theorem gain_clipped_two_orientation_aggregate
    (ed : E→Finset V) (x : E→ℝ) (y : E→ℝ) (p : Finset E→ℝ)
    (ω : ℝ) (cost₁ cost₂ : Finset E→Finset E→ℝ)
    (hp : Law ed p) (hr : ∀ e,1≤(ed e).card)
    (hω0 : 0≤ω) (hω : ω≤1/10^28)
    (hy : ∀ e,0≤y e) (hEnv : ∀ e,marginal p e≤(1+ω)*y e)
    (hw : ∀ e,edgeMass ed x e=min (y e) (marginal p e))
    (hSide : ∀ s,0<p s→∀ k : Bool,
      let w := edgeMass ed x
      budgetSurplus ed x+gainTotalStaticReserve ed w≤
        ((s.card:ℝ)-(∑ e,w e))/3+
          (∑ t,p t*(if k then cost₁ s t else cost₂ s t))+
            29*gainClipD ed Finset.univ (marginal p) w) :
    2*gainHighEnergy ed Finset.univ (marginal p)-
      120*gainClipD ed Finset.univ (marginal p) (edgeMass ed x) ≤
    (∑ s,∑ t,p s*p t*(cost₁ s t+cost₂ s t))-gainSampledStaticReserve ed p := by
  classical
  let w := edgeMass ed x
  let z := marginal p
  let D := gainClipD ed Finset.univ z w
  let Ew := gainHighEnergy ed Finset.univ w
  let Ez := gainHighEnergy ed Finset.univ z
  let R := gainTotalStaticReserve ed w
  let c (k : Bool) (s t : Finset E) := if k then cost₁ s t else cost₂ s t
  have hW : ∀ e,w e≤z e := fun e => (hw e).trans_le (min_le_right _ _)
  have hz (e : E) : 0≤z e := by
    unfold z marginal
    exact Finset.sum_nonneg (fun s _ => by split <;> simp [hp.1])
  have hD : 0≤D := by
    unfold D gainClipD
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (sub_nonneg.mpr (hW e))
      (by linarith only [gainBlockerLoad_nonneg ed Finset.univ z (fun f _ => hz f) e]))
  have HB := gain_clipped_pivot_base_le ed Finset.univ p hp w (fun e _ => hW e)
  simp only [Finset.inter_univ] at HB
  have HO (k : Bool) : Ew+R≤(∑ s,p s*(∑ t,p t*c k s t))+(29+1/3)*D := by
    have HH := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset E)))
      (fun s _ => show p s*(Ew+R)≤p s*(((s.card:ℝ)-(∑ e,w e))/3+
           (∑ t,p t*c k s t)+29*D) from by
        by_cases hpz : p s=0
        · simp [hpz]
        · have H := hSide s (lt_of_le_of_ne (hp.1 s) (Ne.symm hpz)) k
          rw [gain_budgetSurplus_eq_univ_energy] at H
          exact mul_le_mul_of_nonneg_left H (hp.1 s))
    simp only [mul_add,Finset.sum_add_distrib,← mul_div_assoc] at HH
    have Hconst (d : ℝ) : (∑ s,p s*d)=d := by rw [← Finset.sum_mul,hp.2.1,one_mul]
    rw [Hconst Ew,Hconst R,Hconst (29*D)] at HH
    change (∑ s,p s*((s.card:ℝ)-(∑ e,w e))/3)≤D/3 at HB
    linarith only [HH,HB]
  have HE := gain_clipped_high_energy_bound ed Finset.univ z w (fun e _ => hz e) (fun e _ => hW e)
  have HR := gainTotalStaticReserve_pays_sampled ed p y ω hp hr hω0 hω hy hEnv
  have Hw : w=(fun e => min (y e) (marginal p e)) := funext hw
  rw [← Hw] at HR
  have HT : (∑ s,∑ t,p s*p t*(cost₁ s t+cost₂ s t)) =
      (∑ s,p s*(∑ t,p t*c true s t))+(∑ s,p s*(∑ t,p t*c false s t)) := by
    simp only [c,Bool.false_eq_true,if_true,if_false,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [HT]
  change 2*Ez-120*D≤_
  change Ez-Ew≤2*D at HE
  change gainSampledStaticReserve ed p≤2*R at HR
  linarith only [hD,HO true,HO false,HR,HE]

#print axioms gain_clipped_two_orientation_aggregate
end
end FKS
