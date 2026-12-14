import Suite.FKSEqualityCapTwo
import Suite.FKSRetainBudgetCenter

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem star_surcharge_strict_decrease {s t : ℝ} (hs : 2 ≤ s) (ht : s < t) :
    starSurcharge t < starSurcharge s := by
  unfold starSurcharge
  apply (div_lt_div_iff₀ (star_den_pos _) (star_den_pos _)).mpr
  have hp : 0 < s*t-s-t := by
    have H := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ t-1 by linarith only [hs,ht])
    nlinarith only [H,hs,ht]
  have H := mul_pos (sub_pos.mpr ht) hp
  nlinarith only [H]

theorem saturated_clique_uniform (ed : E → Finset V) (x : E → ℝ)
    (e₀ : E) (hk : ∀ e, (ed e₀).card ≤ (ed e).card) (hmin : 2 ≤ (ed e₀).card)
    (hx : Feasible ed x) (hpos : ∀ e, 0 < x e) (hcl : ∀ e f,(ed e ∩ ed f).Nonempty)
    (hY : (∑ e, edgeMass ed x e)=1) :
    (∀ e, (ed e).card=(ed e₀).card) ∧ (↑(ed e₀).card-1 : ℝ) < ∑ e,x e := by
  classical
  let y := edgeMass ed x
  let k := (ed e₀).card
  have h2 (e : E) : 2 ≤ (ed e).card := hmin.trans (hk e)
  have he (e : E) : (ed e).Nonempty := Finset.card_pos.mp (by have H := h2 e; omega)
  have hy (e : E) : 0 < y e :=
    mul_pos (div_pos one_pos (rankFactor_pos (by have H := h2 e; omega))) (hpos e)
  have hp (v : V) : pointMass ed y v ≤ 2/3 := by
    have H := center_point_mass_bound ed x v hx h2
    unfold pointMass
    rw [Finset.sum_filter] at H
    calc
      _ = ∑ e, if v ∈ ed e then edgeMass ed x e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases hv : v ∈ ed e <;> simp [incidence,hv,y]
      _ ≤ _ := H
  have HL : 1+starSurcharge (k:ℝ) ≤ Moments ed y := by
    have hc (b : ℝ) (hb : 2/3 ≤ b) : CappedLaw ed b y :=
      ⟨fun e => (hy e).le,hY,fun v => (hp v).trans hb⟩
    by_cases H : k=2
    · have HH := capped_moment_two_thirds ed y e₀ H (hc _ le_rfl) hcl
      have HE : starSurcharge (k:ℝ) = 1/3 := by rw [H]; norm_num [starSurcharge]
      rwa [HE]
    · have HH := capped_moment_three_quarters ed y e₀ (by change 3 ≤ k; omega)
        (hc _ (by norm_num)) hcl
      simpa [k,starSurcharge] using HH
  have hm : (∑ e, ∑ f, meetingTerm ed x e f)=1 := by
    simp_rw [meetingTerm,if_pos (hcl _ _), ← Finset.mul_sum]
    rw [show (∑ e, edgeMass ed x e)=1 from hY]
    simp only [mul_one]
    exact hY
  have hbase : 0 ≤ cliqueCost ed x := by
    have H := partition_budget (fun _ : E => ()) ed x he hx
    simpa [externalCost,budgetSurplus,cliqueCost,hm,hY] using H
  have hMin (e : E) : 1 ≤ (ed e).card := (by decide : 1 ≤ 2).trans (h2 e)
  have HS := weighted_overlap_charges ed x (fun _ _ => 0) hx.1 hMin hcl (fun e f => by
    simp only [zero_add]
    exact rankExcess_nonneg (hMin e) (hMin f))
  have Hoverlap : Moments ed y ≤ ∑ e, ∑ f, overlapTerm ed x e f := by simpa [y] using HS
  have Hlin : (∑ e, (((ed e).card:ℝ)*discount (ed e).card-1)*y e) =
      ∑ e, starSurcharge ((ed e).card:ℝ)*y e := by
    apply Finset.sum_congr rfl
    intro e _
    rw [star_card_surcharge (hMin e)]
  have Hcost : cliqueCost ed x =
      (∑ e, starSurcharge ((ed e).card:ℝ)*y e) + 1 - ∑ e, ∑ f, overlapTerm ed x e f := by
    unfold cliqueCost internalCost
    simp only [if_true,Finset.sum_sub_distrib,hm]
    change (∑ e, (((ed e).card:ℝ)*discount (ed e).card-1)*y e) +
      (1 - ∑ e, ∑ f, overlapTerm ed x e f) = _
    rw [Hlin]
    ring
  have Hin : starSurcharge (k:ℝ) ≤ ∑ e, starSurcharge ((ed e).card:ℝ)*y e := by
    linarith only [HL,hbase,Hoverlap,Hcost]
  have hUniform (e : E) : (ed e).card = k := by
    by_cases H : (ed e).card = k
    · exact H
    exfalso
    have Hi : (k:ℝ) < (ed e).card := by exact_mod_cast (lt_of_le_of_ne (hk e) (Ne.symm H))
    have Hnon (f : E) :
        starSurcharge ((ed f).card:ℝ)*y f ≤ starSurcharge (k:ℝ)*y f := by
      have hfk : (k:ℝ) ≤ (ed f).card := by exact_mod_cast hk f
      have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hmin
      exact mul_le_mul_of_nonneg_right (star_surcharge_anti hk2 hfk) (hy f).le
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hmin
    have Hstrict := mul_lt_mul_of_pos_right (star_surcharge_strict_decrease hk2 Hi) (hy e)
    have Hsum := Finset.sum_lt_sum (s:=(Finset.univ : Finset E)) (fun e _ => Hnon e)
      ⟨e,Finset.mem_univ _,Hstrict⟩
    rw [← Finset.mul_sum,show (∑ e,y e)=1 from hY,mul_one] at Hsum
    exact (not_lt_of_ge Hin) Hsum
  refine ⟨hUniform,?_⟩
  have HK : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have H' : (∑ e, x e) = rankFactor k := by
    have HY := hY
    simp_rw [edgeMass,hUniform,← Finset.mul_sum] at HY
    have Hdiv : (∑ e, x e)/rankFactor k = 1 := by
      simpa [discount,div_eq_mul_inv,mul_comm] using HY
    simpa only [one_mul] using (div_eq_iff (rankFactor_pos (by omega : 1 ≤ k)).ne').mp Hdiv
  rw [H']
  unfold rankFactor
  have Hk : 0 < (1:ℝ)/k := by positivity
  linarith only [Hk]

#print axioms saturated_clique_uniform
end
end FKS
