import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section

private theorem geom_nonempty_bound (J : Finset ℕ) (y : ℝ)
    (hy : 0≤y) (hy' : y≤1/2) (hJ : ∀ j∈J,1 ≤ j) :
    ∑ j∈J,y^j≤2*y := by
  classical
  by_cases h : J.Nonempty
  · let N := J.max' h
    let s (i:ℕ) := i+1
    have hI : J⊆(Finset.range N).image s := by
      intro j hj
      have H := hJ j hj
      have HM := Finset.le_max' J j hj
      exact Finset.mem_image.mpr ⟨j-1,Finset.mem_range.mpr (by unfold N; omega),by unfold s; omega⟩
    have hgeom : ∑ j∈Finset.range N,y^j≤2 := by
      have hG := geom_sum_mul_neg y N
      have hz : (0:ℝ)≤∑ i∈Finset.range N,y^i := by positivity
      have hle := mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤1-y by linarith) hz
      have hp := pow_nonneg hy N
      linarith
    calc
      _ ≤ ∑ i∈(Finset.range N).image s,y^i :=
        Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _=>by positivity)
      _ = (∑ j∈Finset.range N,y^j)*y := by
        rw [Finset.sum_image (fun a _ b _ h=>by unfold s at h; omega),Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _=>pow_succ _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hgeom hy
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
    positivity

/-- The per-dyad sum over every admissible nonempty continuation length
    is ≤ 2 C³ log(v)^5/v² under the uniform forms/harmonic upper bounds.
    The bound is uniform in the continuation length cutoff. -/
theorem pratt_huge_dyad_geometric (v C : ℝ) (hv : 1≤v) (hC : 0≤C)
    (hSmall : C^2*(Real.log v)^3/v≤1/2)
    (J : Finset ℕ) (hJ : ∀ j∈J,1 ≤ j)
    (H : ℕ→ℝ)
    (hH : ∀ j∈J,H j≤(C*(Real.log v)^2/v)^(j+1)*(C*Real.log v)^j) :
    ∑ j∈J,H j≤2*C^3*(Real.log v)^5/v^2 := by
  let z := C*(Real.log v)^2/v
  let y := C^2*(Real.log v)^3/v
  have hz : 0≤z := by unfold z; positivity
  have hy : 0≤y := by unfold y; have H := Real.log_nonneg hv; positivity
  have E : z*(C*Real.log v)=y := by unfold z y; ring
  calc
    _ ≤ ∑ j∈J,z^(j+1)*(C*Real.log v)^j := Finset.sum_le_sum hH
    _ = z*(∑ j∈J,y^j) := by
      rw [← E,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_succ,mul_pow]
      ring
    _ ≤ z*(2*y) := mul_le_mul_of_nonneg_left (geom_nonempty_bound J y hy hSmall hJ) hz
    _ = _ := by unfold z y; ring

#print axioms pratt_huge_dyad_geometric
end
end Pratt
