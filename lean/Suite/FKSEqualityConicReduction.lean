import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [AddCommGroup X] [Module ℝ X]

/-- Positive conic expressions over a finite list can be compressed
    to a linearly independent support by actual coefficient elimination. -/
theorem nonnegative_cone_reduce (v : I → X) (S : Finset I) (a : I → ℝ)
    (ha : ∀ i∈S, 0 ≤ a i) :
    ∃ T : Finset I, T⊆S ∧ LinearIndependent ℝ (fun i : ↥T => v i.val) ∧
      ∃ b : I → ℝ, (∀ i∈T, 0 ≤ b i) ∧ (∑ i∈T,b i • v i) = ∑ i∈S,a i • v i := by
  classical
  suffices H : ∀ (n : ℕ) (S : Finset I), S.card=n → ∀ a : I → ℝ, (∀ i∈S, 0 ≤ a i) →
      ∃ T : Finset I, T⊆S ∧ LinearIndependent ℝ (fun i : ↥T => v i.val) ∧
        ∃ b : I → ℝ, (∀ i∈T, 0 ≤ b i) ∧ (∑ i∈T,b i • v i) = ∑ i∈S,a i • v i
    from H _ S rfl a ha
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard a ha
    by_cases hLI : LinearIndependent ℝ (fun i : ↥S => v i.val)
    · exact ⟨S,Finset.Subset.refl _,hLI,a,ha,rfl⟩
    rw [Fintype.linearIndependent_iff] at hLI
    push_neg at hLI
    obtain ⟨d,hd,i,hi⟩ := hLI
    have hD : ∃ b : ↥S → ℝ, (∑ i : ↥S,b i • v i.val)=0 ∧ ∃ i, 0 < b i := by
      by_cases hg : 0 < d i
      · exact ⟨d,hd,i,hg⟩
      · refine ⟨fun i => -d i,?_,i,?_⟩
        · simp only [neg_smul,Finset.sum_neg_distrib,hd,neg_zero]
        · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hg) hi)
    obtain ⟨d,hd,j,hj⟩ := hD
    let P := (Finset.univ : Finset ↥S).filter (fun i => 0 < d i)
    let q (i : ↥S) := a i.val / d i
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image P q
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    let t := q i
    have hdi : 0 < d i := (Finset.mem_filter.mp hi).2
    have ht : 0 ≤ t := div_nonneg (ha i.val i.property) hdi.le
    let b (j : I) := if h : j∈S then a j - t*d ⟨j,h⟩ else 0
    have hB (j : I) (hj : j∈S) : 0 ≤ b j := by
      simp only [b,dif_pos hj]
      by_cases hp : 0 < d ⟨j,hj⟩
      · have hc : t ≤ q ⟨j,hj⟩ := hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
        exact sub_nonneg.mpr ((le_div_iff₀ hp).mp hc)
      · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hp)).trans (ha j hj))
    have hiz : b i.val=0 := by
      simp only [b,dif_pos i.property,show t=a i.val / d i from rfl,
        div_mul_cancel₀ _ hdi.ne',sub_self]
    have hSum : (∑ j∈S,b j • v j)=∑ j∈S,a j • v j := by
      have h1 : (∑ j∈S,b j • v j) = ∑ j : ↥S,b j.val • v j.val :=
        Finset.sum_subtype S (fun _ => Iff.rfl) _
      have h2 : (∑ j∈S,a j • v j) = ∑ j : ↥S,a j.val • v j.val :=
        Finset.sum_subtype S (fun _ => Iff.rfl) _
      rw [h1,h2]
      simp_rw [b,dif_pos (Subtype.property _),sub_smul,mul_smul]
      rw [Finset.sum_sub_distrib,← Finset.smul_sum,hd,smul_zero,sub_zero]
    have hSmall : (S.erase i.val).card < n := by
      rw [Finset.card_erase_of_mem i.property,← hcard]
      have Hp := Finset.card_pos.mpr ⟨i.val,i.property⟩
      omega
    obtain ⟨T,hT,hTli,c,hc,hcp⟩ := ih _ hSmall (S.erase i.val) rfl b
      (fun j hj => hB j (Finset.mem_erase.mp hj).2)
    refine ⟨T,hT.trans (Finset.erase_subset _ _),hTli,c,hc,hcp.trans ?_⟩
    have H := Finset.sum_erase_add S (fun j => b j • v j) i.property
    simp only [hiz,zero_smul,add_zero] at H
    exact H.trans hSum

#print axioms nonnegative_cone_reduce
end
end FKS
