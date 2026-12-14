import Suite.FKSSamplingThinningDenominator
import Mathlib.Tactic

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false
noncomputable section
variable {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]

/-- An actual affine support-removal step along an integral circuit.
The minimum ratio is attained at an existing atom. Its one positive
integer circuit coefficient is the only denominator factor introduced. -/
theorem sampling_affine_elimination_grid
    (m : I→Finset E) (w : I→ℚ) (u : I→ℤ) (D : ℕ)
    (hw : ∀ i,0≤w i) (hD : ∀ i,denominatorGrid D (w i))
    (hpos : ∃ i,0<u i)
    (hU : (∑ i,(u i:ℚ))=0)
    (hM : ∀ e,(∑ i,(if e∈m i then (u i:ℚ) else 0))=0) :
    ∃ (p : I) (v : I→ℚ), 0<u p ∧
      (∀ i,0≤v i ∧ denominatorGrid (D*(u p).toNat) (v i)) ∧
      v p=0 ∧ (∑ i,v i)=(∑ i,w i) ∧
      ∀ e,(∑ i,(if e∈m i then v i else 0))=(∑ i,(if e∈m i then w i else 0)) := by
  classical
  let P := (Finset.univ : Finset I).filter (fun i=>0<u i)
  have HP : P.Nonempty := by
    obtain ⟨p,hp⟩ := hpos
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  let q (i : I) : ℚ := w i/(u i:ℚ)
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image P q HP
  have hu : 0<u p := (Finset.mem_filter.mp hp).2
  have hUQ : (0:ℚ)<u p := by exact_mod_cast hu
  let θ := q p
  let v (i : I) := w i-θ*(u i:ℚ)
  have hθ : 0≤θ := div_nonneg (hw p) hUQ.le
  have hV (i : I) : 0≤v i := by
    unfold v
    apply sub_nonneg.mpr
    by_cases hi : 0<u i
    · have HI : (0:ℚ)<u i := by exact_mod_cast hi
      exact (le_div_iff₀ HI).mp (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    · have HI : (u i:ℚ)≤0 := by exact_mod_cast (le_of_not_gt hi)
      exact (mul_nonpos_of_nonneg_of_nonpos hθ HI).trans (hw i)
  have hp' : ((u p).toNat:ℚ)=(u p:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hu.le
  have hVgrid (i : I) : denominatorGrid (D*(u p).toNat) (v i) := by
    obtain ⟨z,hz⟩ := hD i
    obtain ⟨Z,hZ⟩ := hD p
    refine ⟨z*u p-Z*u i,?_⟩
    rw [Nat.cast_mul,hp']
    unfold v θ q
    rw [sub_mul,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    have H₁ : w i*((D:ℚ)*(u p:ℚ))=(z:ℚ)*(u p:ℚ) := by rw [← mul_assoc,hz]
    have H₂ : w p/(u p:ℚ)*(u i:ℚ)*((D:ℚ)*(u p:ℚ))=(Z:ℚ)*(u i:ℚ) := by
      rw [← hZ]
      field_simp [hUQ.ne'] <;> ring
    rw [H₁,H₂]
  have hp0 : v p=0 := by
    unfold v θ q
    rw [div_mul_cancel₀ _ hUQ.ne',sub_self]
  refine ⟨p,v,hu,fun i=>⟨hV i,hVgrid i⟩,hp0,?_,?_⟩
  · unfold v
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hU,mul_zero,sub_zero]
  · intro e
    have H (i : I) :
        (if e∈m i then v i else 0) =
        (if e∈m i then w i else 0)-θ*(if e∈m i then (u i:ℚ) else 0) := by
      by_cases hi : e∈m i <;> simp [hi,v]
    simp_rw [H]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hM e,mul_zero,sub_zero]

#print axioms sampling_affine_elimination_grid
end
end FKS
