import Suite.FKSGroupGainPlaneHit
import Suite.FKSGroupGainPlaneCoefficients

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_plane_outside_fractional_budget (ed : E→Finset V) (x : E→ℝ)
    (S R : Finset E) (k : ℕ) (δ : ℝ)
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (hx : Feasible ed x) (hOutside : ∀ e∈R,e∉S)
    (hδ : 0<δ) (hR : ∀ e∈R,δ≤((planeGround ed S∩ed e).card:ℝ)) :
    (∑ e∈R,x e)≤(k:ℝ)*(rankFactor k-∑ e∈S,x e)/δ := by
  apply (le_div_iff₀ hδ).mpr
  rw [Finset.sum_mul]
  have HE := outside_plane_incident_weight_budget ed x S k hx P hK
  have HA : (∑ e∈R,x e*δ)≤ ∑ e∈R,((planeGround ed S∩ed e).card:ℝ)*x e :=
    Finset.sum_le_sum (fun e he=>by simpa [mul_comm] using mul_le_mul_of_nonneg_right (hR e he) (hx.1 e))
  apply HA.trans
  apply le_trans _ HE
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he=>Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hOutside e he⟩) (fun e _ _=>mul_nonneg (Nat.cast_nonneg _) (hx.1 e))

theorem gain_plane_blocker_marginal_budgets (ed : E→Finset V) (x : E→ℝ) (S : Finset E) (k : ℕ)
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (hx : Feasible ed x) (hi : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (z : E→ℝ) (hZ : ∀ e∉S,z e≤gainRankCoefficient (ed e).card*x e)
    (hr : ∀ e∉S,2≤(ed e).card) :
    let β := rankFactor k-∑ e∈S,x e
    let F := Finset.univ.filter (fun e=>e∉S ∧ entirePlaneBlocker ed S e)
    let H := Finset.univ.filter (fun e=>e∉S ∧ (k:ℝ)/4≤((planeGround ed S∩ed e).card:ℝ))
    let T := Finset.univ.filter (fun e=>e∉S ∧ planeTouches ed S e)
    (∑ e∈F,z e)≤(discount k-1/(2*(k:ℝ)^2))*β ∧
    (∑ e∈H,z e)≤16*(1+1/10^28)*β/(k:ℝ) ∧ (∑ e∈T,z e)≤(k:ℝ)*β := by
  classical
  intro β F H T
  have hk : 2≤k := hK ▸ P.two_le
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have outerF (e : E) (he : e∈F) : e∉S := (Finset.mem_filter.mp he).2.1
  have outerH (e : E) (he : e∈H) : e∉S := (Finset.mem_filter.mp he).2.1
  have outerT (e : E) (he : e∈T) : e∉S := (Finset.mem_filter.mp he).2.1
  have HF := gain_plane_outside_fractional_budget ed x S F k k P hK hx outerF hk0
    (fun e he=>by exact_mod_cast full_blocker_consumes_at_least_rank ed S k P hK e (Finset.mem_filter.mp he).2.2)
  change (∑ e∈F,x e)≤(k:ℝ)*β/(k:ℝ) at HF
  rw [mul_comm, mul_div_cancel_right₀ _ hk0.ne'] at HF
  have HH := gain_plane_outside_fractional_budget ed x S H k ((k:ℝ)/4) P hK hx outerH
    (by positivity) (fun e he=>(Finset.mem_filter.mp he).2.2)
  change (∑ e∈H,x e)≤(k:ℝ)*β/((k:ℝ)/4) at HH
  rw [show (k:ℝ)*β/((k:ℝ)/4)=4*β by field_simp <;> ring] at HH
  have HT := gain_plane_outside_fractional_budget ed x S T k 1 P hK hx outerT (by norm_num)
    (fun e he=>by
      have HH : (planeGround ed S∩ed e).Nonempty := (Finset.mem_filter.mp he).2.2
      exact_mod_cast HH.card_pos)
  simp only [div_one] at HT
  have Hco (e : E) (he : e∈H) : gainRankCoefficient (ed e).card ≤ (4*(1+1/10^28))/(k:ℝ) := by
    let f := (ed e).card
    have hR := hr e (outerH e he)
    have hf : 0<(f:ℝ) := by exact_mod_cast (show 0<f by omega)
    have hy : (1:ℝ)≤f := by exact_mod_cast (show 1≤f from (by decide : 1≤2).trans hR)
    have HP : 1≤(f:ℝ)^3 := one_le_pow₀ hy
    have HE : (1/10^28:ℝ)/(f:ℝ)^3≤1/10^28 :=
      (div_le_iff₀ (pow_pos hf 3)).mpr (le_mul_of_one_le_right (by norm_num) HP)
    have hP := (gain_plane_outside_has_private_point ed S k P hK hi e (outerH e he)).card_pos
    have hSum := Finset.card_sdiff_add_card_inter (ed e) (planeGround ed S)
    rw [Finset.inter_comm (ed e) (planeGround ed S)] at hSum
    have hCard : (planeGround ed S∩ed e).card+1≤f := by omega
    have hCast : ((planeGround ed S∩ed e).card:ℝ)+1≤f := by exact_mod_cast hCard
    have hHeavy : (k:ℝ)/4≤((planeGround ed S∩ed e).card:ℝ) := (Finset.mem_filter.mp he).2.2
    have hRank : (k:ℝ)/4≤rankFactor f := by
      have hNon : 0≤(1:ℝ)/f := by positivity
      unfold rankFactor
      linarith only [hCast,hHeavy,hNon]
    have HG : discount f≤4/(k:ℝ) := by
      unfold discount
      apply (div_le_div_iff₀ (rankFactor_pos (by omega)) hk0).mpr
      linarith only [hRank]
    unfold gainRankCoefficient
    change (1+(1/10^28)/(f:ℝ)^3)*discount f≤_
    exact (mul_le_mul (add_le_add_left HE 1) HG (sampling_discount_nonneg (by omega)) (by norm_num)).trans_eq (by ring)
  refine ⟨?_,?_,?_⟩
  · let g := discount k-1/(2*(k:ℝ)^2)
    have hG : 0≤g := (gain_rank_coefficient_nonnegative (show 1≤k+1 by omega)).trans
      (gain_rank_coefficient_above_next hk)
    calc
      _ ≤∑ e∈F,g*x e := Finset.sum_le_sum (fun e he=>(hZ e (outerF e he)).trans
        (mul_le_mul_of_nonneg_right ((gain_rank_coefficient_antitone (show 1≤k+1 by omega)
          (gain_plane_full_blocker_rank ed S k P hK hi e (outerF e he) (Finset.mem_filter.mp he).2.2)).trans
          (gain_rank_coefficient_above_next hk)) (hx.1 e)))
      _ ≤g*β := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left HF hG
  · calc
      _ ≤∑ e∈H,(4*(1+1/10^28)/(k:ℝ))*x e :=
        Finset.sum_le_sum (fun e he=>(hZ e (outerH e he)).trans (mul_le_mul_of_nonneg_right (Hco e he) (hx.1 e)))
      _ ≤(4*(1+1/10^28)/(k:ℝ))*(4*β) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left HH (by positivity)
      _ = _ := by ring
  · apply le_trans _ HT
    apply Finset.sum_le_sum
    intro e he
    have HC : gainRankCoefficient (ed e).card≤1 :=
      (gain_rank_coefficient_antitone (by decide : 1≤2) (hr e (outerT e he))).trans (by norm_num [gainRankCoefficient,discount,rankFactor])
    exact (hZ e (outerT e he)).trans (mul_le_of_le_one_left (hx.1 e) HC)

#print axioms gain_plane_blocker_marginal_budgets
end
end FKS
