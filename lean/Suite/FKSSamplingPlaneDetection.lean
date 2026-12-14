import Suite.FKSSamplingPlaneSlack
import Suite.FKSEqualityRestriction

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem plane_finset_restricted_feasible (ed : E→Finset V) (x : E→ℝ)
    (S : Finset E) (hx : Feasible ed x) :
    Feasible (fun e : ↥S => ed e.val) (fun e => x e.val) := by
  classical
  refine ⟨fun e => hx.1 e.val,fun v => ?_⟩
  have H : (∑ e∈S,if v∈ed e then x e else 0) =
      (∑ e : ↥S,if v∈ed e.val then x e.val else 0) :=
    Finset.sum_subtype S (fun _ => Iff.rfl) _
  change (∑ e∈vertexRow (fun e : ↥S => ed e.val) v,x e.val)≤1
  simp only [vertexRow,Finset.sum_filter]
  rw [← H,← Finset.sum_filter]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.subset_univ S))
    (fun e _ _ => hx.1 e)).trans (hx.2 v)

theorem near_plane_outside_label_small (ed : E → Finset V) (x : E → ℝ) (S : Finset E) (k : ℕ)
    (P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ))) (hK : P.k=k)
    (hx : Feasible ed x) (e f : E) (he : e∈S) (hf : f∉S)
    (hmeet : (ed e∩ed f).Nonempty) :
    x f≤(k:ℝ)*(rankFactor k-∑ j∈S,x j) := by
  classical
  let ed' (j : ↥S) := ed j.val
  let x' (j : ↥S) := x j.val
  obtain ⟨v,hv⟩ := hmeet
  have hvE := (Finset.mem_inter.mp hv).1
  have hvF := (Finset.mem_inter.mp hv).2
  have hvU : v∈usedVertices ed' :=
    Finset.mem_biUnion.mpr ⟨⟨e,he⟩,Finset.mem_univ _,hvE⟩
  let Q := S.filter (fun j => v∈ed j)
  have hSum : (∑ j∈Q,x j) = MatroidBounds.rankLoad x' (vertexRow ed' v) := by
    have H : (∑ j∈S, if v∈ed j then x j else 0) =
        (∑ j : ↥S, if v∈ed j.val then x j.val else 0) :=
      Finset.sum_subtype S (fun _ => Iff.rfl) _
    simpa only [Q,MatroidBounds.rankLoad,vertexRow,Finset.sum_filter,ed',x'] using H
  have hx' : Feasible ed' x' := plane_finset_restricted_feasible ed x S hx
  have H := Finset.single_le_sum (s:=usedVertices ed')
    (f:=fun u => 1-MatroidBounds.rankLoad x' (vertexRow ed' u))
    (fun u _ => sub_nonneg.mpr (hx'.2 u)) hvU
  change 1-MatroidBounds.rankLoad x' (vertexRow ed' v) ≤ _ at H
  rw [actual_plane_total_slack ed' x' k P hK,← hSum,
    ← Finset.sum_subtype S (fun _ => Iff.rfl) x] at H
  have hSub : insert f Q ⊆ vertexRow ed v := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hQ
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvF⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hQ).2⟩
  have HF : x f + ∑ j∈Q,x j ≤1 := by
    have H0 := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => hx.1 j)).trans (hx.2 v)
    rwa [Finset.sum_insert (fun H => hf (Finset.mem_filter.mp H).1)] at H0
  exact (le_sub_iff_add_le.mpr HF).trans H

/-- The manuscript's actual line detector: filter by the rank, by
    intersection with one anchor line, and by the threshold 1/(2k).
    No enumeration of candidate cliques is used here. -/
theorem actual_near_plane_detector (ed : E → Finset V) (x : E → ℝ) (S : Finset E) (k : ℕ)
    (P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ))) (hK : P.k=k)
    (hx : Feasible ed x) (e : E) (he : e∈S)
    (hβ0 : 0≤rankFactor k-∑ j∈S,x j)
    (hβ : (k:ℝ)*(rankFactor k-∑ j∈S,x j)<1/(2*(k:ℝ))) :
    Finset.univ.filter (fun f => (ed f).card=k ∧ (ed e∩ed f).Nonempty ∧ 1/(2*(k:ℝ))≤x f)=S := by
  classical
  let ed' (j : ↥S) := ed j.val
  let x' (j : ↥S) := x j.val
  let β := rankFactor k-∑ j∈S,x j
  have hk : 2≤k := hK ▸ P.two_le
  have hkR : (2:ℝ)≤k := by exact_mod_cast hk
  have hkP : (0:ℝ)<k := by linarith only [hkR]
  have Hb : β≤(k:ℝ)*β := by
    calc
      β = 1*β := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hkR]) hβ0
  have hsmall : β<1/(2*(k:ℝ)) := Hb.trans_lt hβ
  have hbEq : (∑ j : ↥S,x' j)=∑ j∈S,x j :=
    (Finset.sum_subtype S (fun _ => Iff.rfl) x).symm
  ext f
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨_,hM,hxF⟩
    by_cases hF : f∈S
    · exact hF
    · exfalso
      have H := near_plane_outside_label_small ed x S k P hK hx e f he hF hM
      exact (not_lt_of_ge hxF) (H.trans_lt hβ)
  · intro hf
    have hRank : (ed f).card=k := (P.rank_exact ⟨f,hf⟩).trans hK
    have hMeet : (ed e∩ed f).Nonempty := by
      by_cases h : e=f
      · rw [h,Finset.inter_self]
        exact Finset.card_pos.mp (by rw [hRank]; omega)
      · have HI := P.line_intersection ⟨e,he⟩ ⟨f,hf⟩ (fun H => h (congrArg Subtype.val H))
        apply Finset.card_pos.mp
        exact HI ▸ (by decide : 0 < 1)
    refine ⟨hRank,hMeet,?_⟩
    have hx' : Feasible ed' x' := plane_finset_restricted_feasible ed x S hx
    have H := (actual_plane_each_line_near_uniform ed' x' k P hK hx' ⟨f,hf⟩).1
    change 1/(k:ℝ)-(rankFactor k-∑ j : ↥S,x' j)≤x f at H
    rw [hbEq] at H
    have H' : (1:ℝ)/(k:ℝ)=2*(1/(2*(k:ℝ))) := by field_simp <;> ring
    rw [H'] at H
    exact (by linarith only [hsmall,H] : (1:ℝ)/(2*(k:ℝ))≤x f)

#print axioms actual_near_plane_detector
end
end FKS
