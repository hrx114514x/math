import Suite.FKSGroupGraphCard
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.ENNReal.BigOperators

namespace FKS
open scoped BigOperators ENNReal
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

theorem threshold_boundary_time_iff {d τ σ ℓ : ℝ} (hτ : 0<τ) :
    (ℓ*τ<d ∧ d≤(ℓ+20*σ)*τ) ↔ ℓ∈Ico (d/τ-20*σ) (d/τ) := by
  change (ℓ*τ<d ∧ d≤(ℓ+20*σ)*τ) ↔ d/τ-20*σ≤ℓ ∧ ℓ<d/τ
  constructor
  · rintro ⟨HL,HU⟩
    exact ⟨sub_le_iff_le_add.mpr ((div_le_iff₀ hτ).mpr HU), (lt_div_iff₀ hτ).mpr HL⟩
  · rintro ⟨HL,HU⟩
    exact ⟨(lt_div_iff₀ hτ).mp HU, (div_le_iff₀ hτ).mp (sub_le_iff_le_add.mp HL)⟩

def thresholdBoundaryEvent {J : Type} (I : Finset J) (offset : J→ℝ) (τ σ : ℝ) : Set ℝ :=
  Icc (1/100:ℝ) (1/50) ∩ {ℓ | ∃ j∈I,ℓ*τ<offset j ∧ offset j≤(ℓ+20*σ)*τ}

theorem boundary_event_uniform_bound {J : Type} (I : Finset J)
    (offset : J→ℝ) (τ σ : ℝ) (hτ : 0<τ) (hσ : 0≤σ) :
    (volume.real (thresholdBoundaryEvent I offset τ σ))/(1/100)≤2000*σ*(I.card:ℝ) := by
  let B (j : J) := Ico (offset j/τ-20*σ) (offset j/τ)
  have hSub : thresholdBoundaryEvent I offset τ σ ⊆ ⋃ j∈I, B j := by
    rintro ℓ ⟨_,⟨j,hj,hL,hU⟩⟩
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr
      ⟨hj,(threshold_boundary_time_iff hτ).mp ⟨hL,hU⟩⟩⟩
  have hWidth (j : J) : volume (B j)=ENNReal.ofReal (20*σ) := by
    change volume (Ico (offset j/τ-20*σ) (offset j/τ)) = _
    rw [Real.volume_Ico]
    congr 1
    ring
  have HM := (measure_mono hSub).trans (measure_biUnion_finset_le (μ:=volume) I B)
  simp_rw [hWidth] at HM
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul] at HM
  have HQ := ENNReal.toReal_le_of_le_ofReal (by positivity) HM
  change volume.real (thresholdBoundaryEvent I offset τ σ)≤↑I.card*(20*σ) at HQ
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<1/100)).mpr
  nlinarith only [HQ]

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem component_nontrivial_count_comparison (ed : E→Finset V) (s t : Finset E)
    (C : MatchingLinkComponent ed s t) (hC : 3≤(actualComponentVertices ed s t C).card) :
    let v : ℝ := (actualComponentVertices ed s t C).card
    let d : ℝ := (actualComponentLinks ed s t C).card
    v≤3*(2*d-v) ∧ d/2≤2*d-v := by
  let v := (actualComponentVertices ed s t C).card
  let d := (actualComponentLinks ed s t C).card
  have hV : v≤d+1 := by
    rcases actual_component_graph_card_cases ed s t C with h|h
    · exact h.2.le
    · exact h.2.trans (Nat.le_succ _)
  have Hv : (v:ℝ)≤(d:ℝ)+1 := by exact_mod_cast hV
  have H3 : (3:ℝ)≤v := by exact_mod_cast hC
  change (v:ℝ)≤3*(2*(d:ℝ)-(v:ℝ)) ∧ (d:ℝ)/2≤2*(d:ℝ)-(v:ℝ)
  constructor <;> linarith only [Hv,H3]

/-- One real uniform tolerance draw hits any boundary window of a
    nontrivial actual component with probability at most 7000 σν. -/
theorem actual_component_boundary_uniform_bound (ed : E→Finset V) (s t : Finset E)
    (C : MatchingLinkComponent ed s t) (hC : 3≤(actualComponentVertices ed s t C).card)
    (offset : (↥s)⊕(↥t)→ℝ) (τ σ : ℝ) (hτ : 0<τ) (hσ : 0≤σ) :
    (volume.real (thresholdBoundaryEvent (actualComponentVertices ed s t C) offset τ σ))/(1/100)≤
      7000*σ*(2*((actualComponentLinks ed s t C).card:ℝ)-(actualComponentVertices ed s t C).card) := by
  have H := boundary_event_uniform_bound (actualComponentVertices ed s t C) offset τ σ hτ hσ
  have H3 := (component_nontrivial_count_comparison ed s t C hC).1
  have HN : 0≤2*((actualComponentLinks ed s t C).card:ℝ)-(actualComponentVertices ed s t C).card := by
    have H := (component_nontrivial_count_comparison ed s t C hC).2
    have hh : (0:ℝ)≤(actualComponentLinks ed s t C).card := by positivity
    linarith only [H,hh]
  apply H.trans
  calc
    _ ≤ 2000*σ*(3*(2*((actualComponentLinks ed s t C).card:ℝ)-(actualComponentVertices ed s t C).card)) :=
      mul_le_mul_of_nonneg_left H3 (by positivity)
    _ ≤ _ := by nlinarith only [mul_nonneg hσ HN]

#print axioms actual_component_boundary_uniform_bound
end
end FKS
