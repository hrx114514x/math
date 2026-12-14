import Suite.FKSSamplingMarkedAlternative
import Suite.FKSSamplingReducedGap

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def acceptablePartners (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ) (s : Finset E) (e : E) :
    Finset E := open Classical in Finset.univ.filter (acceptableSinglePartner ed h τ σ s e)

def sampleBadMass (P : Finset E→ℝ) (Bad : Finset E→Prop) : ℝ :=
  open Classical in ∑ m,if Bad m then P m else 0

theorem acceptable_partner_intersecting (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (s : Finset E) (e : E) (hτ : 0<τ) (hσ : σ≤1/1000) (hE : τ≤h e)
    (hne : ∀ i,(ed i).Nonempty) (hH : ∀ i,0≤h i)
    (hTest₂ : ∀ f g,τ≤h f→τ≤h g→Disjoint (ed f) (ed g) →
      (∑ q∈insertionMove ed s {f,g},h q)≤(∑ q∈s,h q)+σ*τ) :
    IsIntersectingSubset ed (acceptablePartners ed h τ σ s e) := by
  classical
  intro f hf g hg
  have HF := (Finset.mem_filter.mp hf).2
  have HG := (Finset.mem_filter.mp hg).2
  exact acceptable_single_partners_intersect ed h s e f g τ σ hτ hσ hE hne hH HF HG
    (hTest₂ f g HF.1 HG.1)

theorem fixed_marked_edge_loss_gap (ed : E→Finset V) (h : E→ℝ) (τ σ eps : ℝ)
    (s : Finset E) (e : E) (P : Finset E→ℝ) (Bad : Finset E→Prop)
    (hτ : 0<τ) (hσ : 0<σ) (hσ' : σ<1/2) (hp : ∀ m,0≤P m) (hP : (∑ m,P m)=1)
    (hH : ∀ i,0≤h i) (hne : ∀ i,(ed i).Nonempty) (he : e∈priceHigh h τ s)
    (hTest : ∀ t,0<P t→¬Bad t→
      (∑ j∈insertionMove ed t {e},h j)≤(∑ j∈t,h j)+σ*τ)
    (hGap : (∑ f∈acceptablePartners ed h τ σ s e,marginal P f)≤1-eps) :
    eps≤sampleBadMass P Bad+∑ t,P t*markedBadBudget ed h τ σ s t := by
  classical
  let Q := acceptablePartners ed h τ σ s e
  let O (t : Finset E) : ℝ := ∑ f∈Q,if f∈t then 1 else 0
  let B (t : Finset E) : ℝ := if Bad t then 1 else 0
  let K (t : Finset E) := markedBadBudget ed h τ σ s t
  have K0 (t : Finset E) : 0≤K t := marked_bad_budget_nonneg ed h τ σ s t hτ hσ hH
  have O0 (t : Finset E) : 0≤O t := Finset.sum_nonneg (fun _ _=>by split <;> norm_num)
  have B0 (t : Finset E) : 0≤B t := by unfold B; split <;> norm_num
  have hEach (t : Finset E) : P t ≤ P t*(O t+B t+K t) := by
    by_cases ht : P t=0
    · simp [ht]
    apply le_trans (by simp : P t≤P t*1)
    apply mul_le_mul_of_nonneg_left _ (hp t)
    by_cases hBad : Bad t
    · have hB : B t=1 := if_pos hBad
      linarith only [hB,O0 t,K0 t]
    have hPos : 0<P t := lt_of_le_of_ne (hp t) (Ne.symm ht)
    rcases marked_pair_alternative ed h τ σ s t e hτ hσ hσ' hH hne he (hTest t hPos hBad) with
      hx|hx
    · obtain ⟨f,hf,hfQ⟩ := hx
      have hh : f∈Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfQ⟩
      have hfT := (Finset.mem_filter.mp hf).1
      have H : (1:ℝ)≤O t := by
        unfold O
        have H := Finset.single_le_sum (s:=Q) (f:=fun j => if j∈t then (1:ℝ) else 0)
          (fun j _=>by dsimp only; split <;> norm_num) hh
        simpa only [if_pos hfT] using H
      linarith only [H,B0 t,K0 t]
    · change 1≤K t at hx
      linarith only [hx,O0 t,B0 t]
  have hB : (∑ t,P t*B t)=sampleBadMass P Bad := by
    simp only [sampleBadMass,B,mul_ite,mul_one,mul_zero]
  have hO : (∑ t,P t*O t)=∑ f∈Q,marginal P f := by
    unfold O marginal
    simp_rw [Finset.mul_sum,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_comm]
  have HH := Finset.sum_le_sum (s:=Finset.univ) (fun t _=>hEach t)
  rw [hP] at HH
  simp_rw [mul_add,Finset.sum_add_distrib,hB,hO] at HH
  have HG : (∑ f∈Q,marginal P f)≤1-eps := hGap
  linarith only [HH,HG]

#print axioms fixed_marked_edge_loss_gap
end
end FKS
