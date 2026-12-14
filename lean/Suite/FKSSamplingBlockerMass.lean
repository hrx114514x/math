import Suite.FKSSamplingOutsidePlaneBudget
import Suite.FKSEqualitySingletonActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- On the original labels, total probability of a plane-touching
    outside edge is ≤ kβ; total probability of an outside edge blocking
    every line is ≤ g_k β. Both counts use actual point-capacity loss. -/
theorem plane_blocker_mass_budget (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (k : ℕ) (hx : Feasible ed x) (he : ∀ e,(ed e).Nonempty)
    (P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ))) (hK : P.k=k) : open Classical in
    let β := rankFactor k-∑ e∈S,x e
    (∑ e∈Finset.univ.filter (fun e => e∉S ∧ planeTouches ed S e),edgeMass ed x e)≤(k:ℝ)*β ∧
    (∑ e∈Finset.univ.filter (fun e => e∉S ∧ entirePlaneBlocker ed S e),edgeMass ed x e)≤discount k*β := by
  classical
  let β := rankFactor k-∑ e∈S,x e
  let T := (Finset.univ : Finset E).filter (fun e => e∉S)
  let F := (Finset.univ : Finset E).filter (fun e => e∉S ∧ entirePlaneBlocker ed S e)
  let M := (Finset.univ : Finset E).filter (fun e => e∉S ∧ planeTouches ed S e)
  let q (e : E) := ((planeGround ed S∩ed e).card:ℝ)*x e
  have hQ (e : E) : 0≤q e := mul_nonneg (by positivity) (hx.1 e)
  have HQ : (∑ e∈T,q e)≤(k:ℝ)*β := outside_plane_incident_weight_budget ed x S k hx P hK
  have hk : 2≤k := hK ▸ P.two_le
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  refine ⟨?_,?_⟩
  · have hsub : M⊆T := fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩
    have H (e : E) (he' : e∈M) : edgeMass ed x e≤q e := by
      have hPos : (1:ℝ)≤(planeGround ed S∩ed e).card := by
        exact_mod_cast (Finset.card_pos.mpr (Finset.mem_filter.mp he').2.2)
      exact mul_le_mul_of_nonneg_right ((discount_rank_le_one (Finset.card_pos.mpr (he e))).trans hPos)
        (hx.1 e)
    exact ((Finset.sum_le_sum H).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hQ e))).trans HQ
  · have hsub : F⊆T := fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩
    have hR (e : E) (he' : e∈F) : k≤(planeGround ed S∩ed e).card :=
      full_blocker_consumes_at_least_rank ed S k P hK e (Finset.mem_filter.mp he').2.2
    have hX : (∑ e∈F,x e)≤β := by
      apply (le_of_mul_le_mul_left _ hkR)
      have HU (e : E) (h : e∈F) : (k:ℝ)*x e≤q e := by
        change (k:ℝ)*x e≤((planeGround ed S∩ed e).card:ℝ)*x e
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR e h) (hx.1 e)
      rw [Finset.mul_sum]
      exact ((Finset.sum_le_sum HU).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hQ e))).trans HQ
    have H (e : E) (he' : e∈F) : edgeMass ed x e≤discount k*x e := by
      have H' : k≤(ed e).card := (hR e he').trans (Finset.card_le_card (Finset.inter_subset_right))
      exact mul_le_mul_of_nonneg_right (sampling_discount_le (by omega) H') (hx.1 e)
    have H1 := Finset.sum_le_sum H
    rw [← Finset.mul_sum] at H1
    exact H1.trans (mul_le_mul_of_nonneg_left hX (sampling_discount_nonneg (by omega)))

theorem plane_line_discount_total (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (k : ℕ) (P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ))) (hK : P.k=k) :
    (∑ e∈S,edgeMass ed x e)=1-discount k*(rankFactor k-∑ e∈S,x e) := by
  classical
  have hk : 2≤k := hK ▸ P.two_le
  have hP : discount k*rankFactor k=1 := by
    unfold discount
    exact one_div_mul_cancel (rankFactor_pos (by omega)).ne'
  calc
    _ = ∑ e∈S,discount k*x e := by
      apply Finset.sum_congr rfl
      intro e he
      have he' : (ed e).card=k := (P.rank_exact ⟨e,he⟩).trans hK
      simp only [edgeMass,he']
    _ = _ := by rw [← Finset.mul_sum,mul_sub,hP]; ring

#print axioms plane_blocker_mass_budget
#print axioms plane_line_discount_total
end
end FKS
