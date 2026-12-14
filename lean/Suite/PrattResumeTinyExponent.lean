import Suite.PrattResumePlaneTreeRuns
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.GeomSum

open scoped BigOperators
namespace Pratt
noncomputable section

/-- Uniform choice of the geometric ratio in the manuscript's tiny-frontier
    moment estimate, retaining the exact exponential saving. -/
theorem pratt_tiny_exponential_majorant (S : Finset ℕ) (a U P Q θ : ℝ) (k : ℕ)
    (ha : 0<a) (hU : 0≤U) (hP : 0≤P) (hQ : 0≤Q)
    (hθ : 0≤θ) (hθHalf : θ≤1/2) (hθExp : θ≤Real.exp (-5/a))
    (hJ : ∀ j∈S, a*U*k≤(j:ℝ))
    (hPExp : P≤Real.exp (4*U*k)) :
    Q*P*(∑ j∈S,θ^j) ≤ 2*Q*Real.exp (-U*k) := by
  classical
  by_cases hS : S.Nonempty
  · let J := S.min' hS
    have hMin : J∈S := Finset.min'_mem _ _
    let N := (S.max' hS)+1
    let T := Finset.range N
    let g (j : ℕ) := j+J
    have hSsub : S ⊆ T.image g := by
      intro j hj
      have hJj : J≤j := Finset.min'_le _ _ hj
      have hjmax : j≤S.max' hS := Finset.le_max' _ _ hj
      exact Finset.mem_image.mpr ⟨j-J,Finset.mem_range.mpr (by unfold N; omega),by unfold g; omega⟩
    have hInject : Function.Injective g := by intro x y E; unfold g at E; omega
    have hgeom : ∑ i∈T, θ^i≤2 := by
      have H := geom_sum_mul_neg θ N
      have hnon : 0≤∑ i ∈ Finset.range N, θ^i := by positivity
      have hle : (∑ i ∈ Finset.range N, θ^i)*(1/2:ℝ)≤
          (∑ i ∈ Finset.range N, θ^i)*(1-θ) :=
        mul_le_mul_of_nonneg_left (by linarith) hnon
      have hn := pow_nonneg hθ N
      unfold T
      linarith
    have htail : ∑ j∈S,θ^j ≤ 2*θ^J := by
      calc
        _ ≤ ∑ j∈T.image g,θ^j := Finset.sum_le_sum_of_subset_of_nonneg hSsub
          (fun j _ _ => pow_nonneg hθ j)
        _ = (∑ i∈T,θ^i)*θ^J := by
          rw [Finset.sum_image (fun x _ y _ E=>hInject E),Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          exact pow_add _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hgeom (pow_nonneg hθ _)
    have hRate : θ^J≤Real.exp (-5*U*k) := by
      refine (pow_le_pow_left₀ hθ hθExp _).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hV := hJ J hMin
      calc
        (J:ℝ)*(-5/a) = (-5*(J:ℝ))/a := by ring
        _ ≤ -5*(U*k) := by
          -- The rate is more negative when the number of available edges grows.
          apply (div_le_iff₀ ha).mpr
          nlinarith only [hV]
        _ = -5*U*k := by ring

    calc
      _ ≤ Q*P*(2*θ^J) := mul_le_mul_of_nonneg_left htail (mul_nonneg hQ hP)
      _ ≤ Q*P*(2*Real.exp (-5*U*k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRate (by norm_num)) (mul_nonneg hQ hP)
      _ ≤ Q*Real.exp (4*U*k)*(2*Real.exp (-5*U*k)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPExp hQ) (by positivity)
      _ = _ := by
        rw [show Q*Real.exp (4*U*k)*(2*Real.exp (-5*U*k))=
          2*Q*(Real.exp (4*U*k)*Real.exp (-5*U*k)) by ring,
          ← Real.exp_add,show 4*U*k + -5*U*k = -U*k by ring]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
    positivity

#print axioms pratt_tiny_exponential_majorant
end
end Pratt
