import Suite.FKSGroupGainCleanPartners

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainBlockerLoad (ed : E→Finset V) (H : Finset E) (z : E→ℝ) (e : E) : ℝ :=
  ∑ f∈blockers ed H e,z f

def gainHighEnergy (ed : E→Finset V) (H : Finset E) (z : E→ℝ) : ℝ :=
  ∑ e∈H,z e*(gainBlockerLoad ed H z e-1)

def gainClipD (ed : E→Finset V) (H : Finset E) (z w : E→ℝ) : ℝ :=
  ∑ e∈H,(z e-w e)*(1+gainBlockerLoad ed H z e)

def gainHighMoment (ed : E→Finset V) (H : Finset E) (z : E→ℝ) : ℝ :=
  ∑ e∈H,z e/((ed e).card:ℝ)^3

theorem gainBlockerLoad_sub (ed : E→Finset V) (H : Finset E) (z w : E→ℝ) (e : E) :
    gainBlockerLoad ed H z e-gainBlockerLoad ed H w e =
      gainBlockerLoad ed H (fun f => z f-w f) e := by
  simp only [gainBlockerLoad,Finset.sum_sub_distrib]

theorem gainBlockerLoad_nonneg (ed : E→Finset V) (H : Finset E) (z : E→ℝ)
    (hz : ∀ e∈H,0≤z e) (e : E) :
    0≤gainBlockerLoad ed H z e :=
  Finset.sum_nonneg fun f hf => hz f (Finset.mem_filter.mp hf).1

theorem gainBlockerLoad_weighted_symm (ed : E→Finset V) (H : Finset E) (z w : E→ℝ) :
    (∑ e∈H,z e*gainBlockerLoad ed H w e) =
      ∑ e∈H,w e*gainBlockerLoad ed H z e := by
  classical
  simp only [gainBlockerLoad,blockers,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  by_cases HD : Disjoint (ed e) (ed f)
  · simp [HD,HD.symm]
  · have HD' : ¬Disjoint (ed f) (ed e) := fun h => HD h.symm
    simp [HD,HD',mul_comm]

/-- The actual high-blocker energy lost by clipping is bounded by
twice the manuscript's D′, not merely by an abstract norm bound. -/
theorem gain_clipped_high_energy_bound (ed : E→Finset V) (H : Finset E) (z w : E→ℝ)
    (hz : ∀ e∈H,0≤z e) (hW : ∀ e∈H,w e≤z e) :
    gainHighEnergy ed H z-gainHighEnergy ed H w≤2*gainClipD ed H z w := by
  classical
  let d (e : E) := z e-w e
  have hd (e : E) (he : e∈H) : 0≤d e := sub_nonneg.mpr (hW e he)
  have HX : gainHighEnergy ed H z-gainHighEnergy ed H w =
    (∑ e∈H,d e*(gainBlockerLoad ed H z e-1))+
      (∑ e∈H,w e*gainBlockerLoad ed H d e) := by
    unfold gainHighEnergy
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have HDiff := gainBlockerLoad_sub ed H z w e
    change gainBlockerLoad ed H z e-gainBlockerLoad ed H w e=gainBlockerLoad ed H d e at HDiff
    rw [← HDiff]
    dsimp only [d]
    ring
  rw [HX]
  have H₁ : (∑ e∈H,d e*(gainBlockerLoad ed H z e-1))≤
      ∑ e∈H,d e*(1+gainBlockerLoad ed H z e) := by
    apply Finset.sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_left (by linarith only) (hd e he)
  have H₂ : (∑ e∈H,w e*gainBlockerLoad ed H d e)≤
      ∑ e∈H,z e*gainBlockerLoad ed H d e := by
    exact Finset.sum_le_sum (fun e he =>
      mul_le_mul_of_nonneg_right (hW e he) (gainBlockerLoad_nonneg ed H d hd e))
  rw [gainBlockerLoad_weighted_symm ed H z d] at H₂
  have H₃ : (∑ e∈H,d e*gainBlockerLoad ed H z e)≤
      ∑ e∈H,d e*(1+gainBlockerLoad ed H z e) := by
    apply Finset.sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_left (by linarith only) (hd e he)
  change _+_≤2*(∑ e∈H,d e*(1+gainBlockerLoad ed H z e))
  linarith only [H₁,H₂,H₃]

theorem gain_clip_delta_of_target (z y ω k : ℝ) (hy : 0≤y) (hω : 0≤ω) (hk : 0<k)
    (hz : 0≤z) (hZ : z≤(1+ω/k^3)*y) :
    0≤z-min y z ∧ z-min y z≤ω*(z/k^3) := by
  have hk' : 0<k^3 := pow_pos hk _
  refine ⟨sub_nonneg.mpr (min_le_right _ _),?_⟩
  by_cases H : z≤y
  · rw [min_eq_right H,sub_self]
    exact mul_nonneg hω (div_nonneg hz hk'.le)
  · rw [min_eq_left (le_of_lt (lt_of_not_ge H))]
    have H' : z-y≤ω*(y/k^3) := by
      have HC : (1+ω/k^3)*y=y+ω*(y/k^3) := by ring
      rw [HC] at hZ
      linarith only [hZ]
    exact H'.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_of_lt (lt_of_not_ge H)) hk'.le) hω)

#print axioms gain_clipped_high_energy_bound
end
end FKS
