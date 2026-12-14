import Suite.FKSGroupGainOmissionPair
import Suite.FKSGroupGainPairAverage

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainExpectedLowPair (ed : E→Finset V) (h : E→ℝ) (H : Finset E) (δ : ℝ)
    (p : Finset E→ℝ) : ℝ := gainPairAverage p (gainLowPair ed h H δ)

theorem gain_omission_as_pair_count (H : Finset E) (C : Finset E→E→Finset E) (p : Finset E→ℝ) :
    gainOmitted H C p=gainPairAverage p (fun s t => (gainOmittedCount H C s t:ℝ)) := by
  classical
  unfold gainOmitted gainPairAverage
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  let O := H\gainCovered H C s
  have Hset (t : Finset E) : (t∩H).filter (fun e => e∈O)=t∩O := by
    ext e
    simp only [O,Finset.mem_filter,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have HE (t : Finset E) : (gainOmittedCount H C s t:ℝ)=∑ e∈t∩O,(1:ℝ) := by
    unfold gainOmittedCount
    change (((t∩H).filter (fun e => e∈O)).card:ℝ)=_
    rw [Hset]
    simp
  simp_rw [HE]
  have HH := gain_sum_marginal_selected O p (fun _ => (1:ℝ))
  simpa only [mul_one] using HH.symm

theorem gain_low_pair_nonneg (ed : E→Finset V) (h : E→ℝ) (H s t : Finset E) (δ : ℝ)
    (hδ : 0<δ) (hh : ∀ e,0≤h e) : 0≤gainLowPair ed h H δ s t :=
  Finset.sum_nonneg (fun e _ => div_nonneg (gainLowCost_nonneg ed h H s e hh) hδ.le)

/-- The actual omitted clean-exchange mass is charged to nonisolated
high links, one low-interference statistic in each orientation, and
the probability of exceptional draws. Time cutoffs are represented
by the high set and positive tolerance δ. -/
theorem gain_B0_bound_actual
    (ed : E→Finset V) (H : Finset E) (h : E→ℝ) (p : Finset E→ℝ)
    (δ ε ρ : ℝ) (bad : Finset (Finset E))
    (hne : ∀ e,(ed e).Nonempty) (hh : ∀ e,0≤h e) (hp : Law ed p)
    (hδ : 0<δ) (hε : ε≤δ)
    (hHigh : ∀ e∈H,ε+6*δ<h e)
    (hNear : ∀ s,0<p s→s∉bad→∀ t,Matching ed t→capacityPrice h t≤capacityPrice h s+ε)
    (hBad : (∑ s∈bad,p s)≤ρ) :
    gainOmitted H (gainDeclaredPartners ed h H δ bad) p≤
      gainExpectedNonIsolatedLinks ed H p + 2*gainExpectedLowPair ed h H δ p+
        2*(Fintype.card E:ℝ)*ρ := by
  classical
  let C := gainDeclaredPartners ed h H δ bad
  let B (s : Finset E) : ℝ := if s∈bad then 1 else 0
  let n : ℝ := Fintype.card E
  have hBn (s : Finset E) : 0≤B s := by unfold B; split <;> norm_num
  have hN : 0≤n := by positivity
  have hP (s t : Finset E) (hs : 0<p s) (ht : 0<p t) :
      (gainOmittedCount H C s t:ℝ)≤(gainNonIsolatedLinks ed H s t:ℝ)+
        gainLowPair ed h H δ s t+gainLowPair ed h H δ t s+n*(B s+B t) := by
    have hC0 : (gainOmittedCount H C s t:ℝ)≤n := by
      change (((t∩H).filter (fun e => e∈H\gainCovered H C s)).card:ℝ)≤(Fintype.card E:ℝ)
      exact_mod_cast Finset.card_le_univ ((t∩H).filter (fun e => e∈H\gainCovered H C s))
    have hL₁ := gain_low_pair_nonneg ed h H s t δ hδ hh
    have hL₂ := gain_low_pair_nonneg ed h H t s δ hδ hh
    have hD : 0≤(gainNonIsolatedLinks ed H s t:ℝ) := by positivity
    by_cases hS : s∈bad
    · have hB : n≤n*(B s+B t) := by
        have H : B s=1 := if_pos hS
        rw [H,mul_add,mul_one]
        exact le_add_of_nonneg_right (mul_nonneg hN (hBn t))
      linarith only [hC0,hB,hD,hL₁,hL₂]
    by_cases hT : t∈bad
    · have hB : n≤n*(B s+B t) := by
        have H : B t=1 := if_pos hT
        rw [H,mul_add,mul_one]
        exact le_add_of_nonneg_left (mul_nonneg hN (hBn s))
      linarith only [hC0,hB,hD,hL₁,hL₂]
    · have HO := gain_omission_nonexceptional_pair_bound ed h H δ ε bad s t
        hne hh hδ hε (hp.2.2 s hs) (hp.2.2 t ht) (hNear s hs hS) (hNear t ht hT) hS hHigh
      have HX : 0≤n*(B s+B t) := mul_nonneg hN (add_nonneg (hBn s) (hBn t))
      exact HO.trans (le_add_of_nonneg_right HX)
  have HE := gainPairAverage_mono_on_support p _ _ hp.1 hP
  have HB : (∑ s,p s*B s)=(∑ s∈bad,p s) := by
    simp only [B,mul_ite,mul_one,mul_zero]
    rw [← Finset.sum_filter]
    have HS : (Finset.univ.filter (fun s => s∈bad))=bad := by ext s; simp
    rw [HS]
  have Hexcept : gainPairAverage p (fun s t => n*(B s+B t))≤2*n*ρ := by
    rw [gainPairAverage_scale,gainPairAverage_add,gainPairAverage_first p B hp.2.1,
      gainPairAverage_second p B hp.2.1,HB]
    have HH := mul_le_mul_of_nonneg_left (add_le_add hBad hBad) hN
    convert HH using 1 <;> ring
  rw [gain_omission_as_pair_count]
  apply HE.trans
  rw [gainPairAverage_add,gainPairAverage_add,gainPairAverage_add,gainPairAverage_swap p (gainLowPair ed h H δ)]
  change gainExpectedNonIsolatedLinks ed H p + gainExpectedLowPair ed h H δ p+
    gainExpectedLowPair ed h H δ p+gainPairAverage p (fun s t => n*(B s+B t))≤_
  linarith only [Hexcept]

#print axioms gain_B0_bound_actual
end
end FKS
