import Suite.PPTV15MatrixWitness
import Mathlib.LinearAlgebra.DFinsupp

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder InnerProductSpace
noncomputable section
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
variable [DecidableEq A] [DecidableEq B] [DecidableEq I] [Nonempty B]

/-- The actual manuscript witness from the sole covering condition.
The finite support-wise decompositions are obtained within Lean,
not taken as an additional geometric premise. -/
theorem cover_gives_actual_separable_witness
    (U : I→Submodule ℂ (A→ℂ)) (P : I→Matrix A A ℂ) (Q : I→Matrix B B ℂ)
    (hp : ∀ i, (P i).IsHermitian) (hpi : ∀ i, P i*P i=P i)
    (hq : ∀ i, (Q i).IsHermitian) (hqi : ∀ i, Q i*Q i=Q i)
    (hf : ∀ i a, a∈U i → P i*ᵥa=a)
    (α : A→ℂ)
    (cover : ∀ y : B→ℂ, y≠0 → α∈⨆ i, ⨆ (_ : Q i*ᵥy≠0),U i) :
    ∃ c : ℝ, 0<c ∧ ∀ X : Matrix (A×B) (A×B) ℂ, productSeparable X →
      c*(((pairOuter α α) ⊗ₖ (1:Matrix B B ℂ))*X).trace.re ≤
        ∑ i,(((P i) ⊗ₖ (Q i))*X).trace.re := by
  classical
  let G := (Finset.univ : Finset (Finset I)).filter (fun S => α∈⨆ i∈S,U i)
  have hG (S : Finset I) (hs : S∈G) : ∃ z : I→A→ℂ,
      (∀ i,z i∈U i) ∧ (∑ i∈S,z i)=α := by
    obtain ⟨m,hm⟩ := (Submodule.mem_iSup_finset_iff_exists_sum U α).mp (Finset.mem_filter.mp hs).2
    exact ⟨fun i => (m i).val,fun i => (m i).property,hm⟩
  let s (S : Finset I) : I→A→ℂ := if hs : S∈G then Classical.choose (hG S hs) else 0
  have ss (S : Finset I) (hs : S∈G) :
      (∀ i,s S i∈U i) ∧ (∑ i∈S,s S i)=α := by
    unfold s
    rw [dif_pos hs]
    exact Classical.choose_spec (hG S hs)
  have y1 : (Metric.sphere (0:EuclideanSpace ℂ B) 1).Nonempty := by
    let i : B := Classical.choice ‹Nonempty B›
    let x := euclideanVec (Pi.single i (1:ℂ))
    refine ⟨x,?_⟩
    have hx : quadSize (Pi.single i (1:ℂ))=1 := by
      unfold quadSize
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_apply,hj]
      · simp
    have e : ‖x‖^2=1 := (euclidean_norm_quadSize _).trans hx
    have ex : ‖x‖=1 := by nlinarith [norm_nonneg x]
    simpa [Metric.mem_sphere,dist_zero_right] using ex
  apply matrix_separable_witness_of_active_cover P Q hp hpi hq hqi α y1 G s
    (fun S hs => (ss S hs).2) (fun S hs i _ => hf i _ ((ss S hs).1 i))
  intro y hy
  let S := (Finset.univ : Finset I).filter (fun i => Q i*ᵥy≠0)
  have hEq (i : I) : (i∈S) ↔ Q i*ᵥy≠0 := by simp [S]
  have e : (⨆ i, ⨆ (_ : Q i*ᵥy≠0),U i) ≤ ⨆ i∈S,U i := by
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    exact le_iSup_of_le i (le_iSup_of_le ((hEq i).mpr hi) le_rfl)
  have hS : S∈G := Finset.mem_filter.mpr ⟨Finset.mem_univ S,e (cover y hy)⟩
  exact ⟨S,hS,fun i hi => (hEq i).mp hi⟩

#print axioms cover_gives_actual_separable_witness
end
end LeanSuite.PPTSlot
