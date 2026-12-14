import Suite.FKSGroupGainPlaneAvailability
import Suite.FKSGroupGainPlaneMass

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3900000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_actual_one_plane_restore (ed : E→Finset V) (x : E→ℝ) (S : Finset E) (k : ℕ)
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (hx : Feasible ed x) (hi : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hβ0 : 0≤rankFactor k-∑ e∈S,x e) (hβ : rankFactor k-∑ e∈S,x e≤(64/10^6)/(k:ℝ))
    (hr : ∀ e∉S,2≤(ed e).card)
    (p : Finset E→ℝ) (hp : Law ed p)
    (hout : ∀ m,0<p m→Disjoint m S)
    (hUnique : ∀ m,0<p m→(planeTouchSet ed S m).card≤1)
    (hMarg : ∀ e∉S,marginal p e≤gainRankCoefficient (ed e).card*x e) :
    ∃ r,Law ed r ∧ (∀ e∉S,marginal r e=marginal p e)∧
      ∀ e∈S,marginal r e=gainPlaneLineDemand ed x S k e := by
  classical
  let β := rankFactor k-∑ e∈S,x e
  let av (m : Finset E) := planeAvail ed S m
  let F := Finset.univ.filter (fun e=>e∉S ∧ entirePlaneBlocker ed S e)
  let H := Finset.univ.filter (fun e=>e∉S ∧ (k:ℝ)/4≤((planeGround ed S∩ed e).card:ℝ))
  let T := Finset.univ.filter (fun e=>e∉S ∧ planeTouches ed S e)
  let Free (m : Finset E) := av m=S
  let Partial (m : Finset E) := 0<p m ∧ (av m).Nonempty ∧ ¬Free m
  let Heavy (m : Finset E) := Partial m ∧ ∃ f∈m, f∈H
  let Light (m : Finset E) := Partial m ∧ ¬∃ f∈m, f∈H
  have hS : S.Nonempty := Finset.card_pos.mp (by rw [(gain_plane_square ed S k P hK).1]; omega)
  let pick (m : Finset E) : ↥S := if hm : (av m).Nonempty then
    ⟨hm.choose,(Finset.mem_filter.mp hm.choose_spec).1⟩ else ⟨hS.choose,hS.choose_spec⟩
  have hk : 2≤k := hK ▸ P.two_le
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hPos (e : E) (he : e∈S) := (gain_plane_line_demands_bounds ed x S k P hK hx hβ0 hβ).1 e he
  obtain ⟨HF,HH,HT⟩ := gain_plane_blocker_marginal_budgets ed x S k P hK hx hi (marginal p) hMarg hr
  change (∑ e∈F,marginal p e)≤(discount k-1/(2*(k:ℝ)^2))*β at HF
  change (∑ e∈H,marginal p e)≤16*(1+1/10^28)*β/(k:ℝ) at HH
  change (∑ e∈T,marginal p e)≤(k:ℝ)*β at HT
  have hHeavy : (∑ m,if Heavy m then p m else 0)≤16*(1+1/10^28)*β/(k:ℝ) :=
    (event_bound_from_matching_marginals p hp.1 H Heavy (fun _ _ h=>h.2)).trans HH
  have hLight : (∑ m,if Light m then p m else 0)≤(k:ℝ)*β := by
    apply le_trans _ HT
    apply event_bound_from_matching_marginals p hp.1 T Light
    intro m hm h
    obtain ⟨f,hf,hT⟩ := not_all_plane_lines_has_touch ed S m h.1.2.2
    exact ⟨f,hf,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hfS=>(Finset.disjoint_left.mp (hout m hm)) hf hfS,hT⟩⟩
  have hFull : (∑ m,if ¬(av m).Nonempty then p m else 0)≤(discount k-1/(2*(k:ℝ)^2))*β := by
    apply le_trans _ HF
    apply event_bound_from_matching_marginals p hp.1 F (fun m=>¬(av m).Nonempty)
    intro m hm h
    obtain ⟨f,hf,hF⟩ := no_plane_line_has_blocker ed S m hS (hUnique m hm) h
    exact ⟨f,hf,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hfS=>(Finset.disjoint_left.mp (hout m hm)) hf hfS,hF⟩⟩
  have hMass : (∑ m,if Heavy m∨Light m∨Free m then p m else 0)+
      (∑ m,if ¬(av m).Nonempty then p m else 0)=1 := by
    rw [← Finset.sum_add_distrib,← hp.2.1]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : 0<p m
    · by_cases hv : (av m).Nonempty
      · by_cases hFree : Free m
        · simp [hFree,hv]
        · by_cases Hh : ∃ f∈m,f∈H <;> simp [Heavy,Light,Partial,hm,hv,hFree,Hh]
      · have hFree : ¬Free m := fun H=>hv (H.symm ▸ hS)
        simp [Heavy,Light,Partial,hv,hFree]
    · have h0 : p m=0 := le_antisymm (le_of_not_gt hm) (hp.1 m)
      simp only [h0,ite_self,add_zero]
  refine gain_plane_restore_from_row_budgets ed x S k p hp hout Heavy Light Free pick ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact (div_nonneg (by norm_num) (sq_nonneg _)).trans (hPos j hj)
  · intro m hm
    have H := hm.1.2.1
    have hM : (pick m).1∈av m := by simpa only [pick,dif_pos H] using H.choose_spec
    exact (Finset.mem_filter.mp hM).2
  · intro m hm
    obtain ⟨f,hf,hF⟩ := not_all_plane_lines_has_touch ed S m hm.1.2.2
    have hO : f∉S := fun h=>(Finset.disjoint_left.mp (hout m hm.1.1)) hf h
    have hSmall : ((planeGround ed S∩ed f).card:ℝ)<(k:ℝ)/4 := by
      apply lt_of_not_ge
      intro Hf
      exact hm.2 ⟨f,hf,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hO,Hf⟩⟩
    exact gain_plane_light_available_demand ed x S m k P hK f hf hF (hUnique _ hm.1.1) hSmall hPos
  · intro m hm j hj
    have H : j∈av m := hm.symm ▸ hj
    exact (Finset.mem_filter.mp H).2
  · intro m hm H
    exact (H.elim (fun hh=>hh.1.2.2) (fun hh=>hh.1.2.2)) hm
  · intro j hj
    have Hβ := mul_le_mul_of_nonneg_left hβ (show (0:ℝ)≤16*(1+1/10^28) by norm_num)
    have HG := div_le_div_of_nonneg_right Hβ hk0.le
    have HH' : (16*(1+1/10^28)*β)/(k:ℝ)≤(1/500:ℝ)/(k:ℝ)^2 := by
      apply HG.trans
      have HE : (16*(1+1/10^28:ℝ)*((64/10^6)/(k:ℝ)))/(k:ℝ)=
          (16*(1+1/10^28)*(64/10^6))/(k:ℝ)^2 := by ring
      rw [HE]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    have HHH : (1/500:ℝ)/(k:ℝ)^2≤((999/1000:ℝ)/(k:ℝ)^2)/2 := by
      rw [show ((999/1000:ℝ)/(k:ℝ)^2)/2=(999/2000:ℝ)/(k:ℝ)^2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    have HR : (∑ m,@ite ℝ (Heavy m) (Classical.propDecidable _) (p m) 0)=
        ∑ m,if Heavy m then p m else 0 :=
      Finset.sum_congr rfl (fun m _=>by by_cases Hm : Heavy m <;> simp only [Hm,if_true,if_false])
    rw [HR]
    exact (hHeavy.trans (HH'.trans HHH)).trans (div_le_div_of_nonneg_right (hPos j hj) (by norm_num))
  · have Hβ := mul_le_mul_of_nonneg_left hβ hk0.le
    rw [show (k:ℝ)*((64/10^6)/(k:ℝ))=(64/10^6:ℝ) by field_simp <;> ring] at Hβ
    have Hβ' : (k:ℝ)*β≤(1/4:ℝ) := Hβ.trans (by norm_num)
    have HR : (∑ m,@ite ℝ (Light m) (Classical.propDecidable _) (p m) 0)=
        ∑ m,if Light m then p m else 0 :=
      Finset.sum_congr rfl (fun m _=>by by_cases Hm : Light m <;> simp only [Hm,if_true,if_false])
    rw [HR]
    exact hLight.trans Hβ' 
  · have H := (gain_plane_line_demands_bounds ed x S k P hK hx hβ0 hβ).2
    change (∑ e∈S,gainPlaneLineDemand ed x S k e)≤1-(discount k-1/(2*(k:ℝ)^2))*β at H
    have HR : (∑ m,@ite ℝ (Heavy m∨Light m∨Free m) (Classical.propDecidable _) (p m) 0)=
        ∑ m,if Heavy m∨Light m∨Free m then p m else 0 :=
      Finset.sum_congr rfl (fun m _=>by by_cases Hm : Heavy m∨Light m∨Free m <;> simp only [Hm,if_true,if_false])
    have hFit : (∑ e∈S,gainPlaneLineDemand ed x S k e)≤
        ∑ m,if Heavy m∨Light m∨Free m then p m else 0 := by linarith only [H,hFull,hMass]
    first
    | exact hFit
    | rwa [HR]
    | rwa [← HR] at hFit
    | convert hFit using 1
      apply Finset.sum_congr rfl
      intro m _
      by_cases Hm : Heavy m∨Light m∨Free m <;> simp only [Hm,if_true,if_false]


#print axioms gain_actual_one_plane_restore
end
end FKS
