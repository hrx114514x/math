import Suite.FranklV22YZLateActualFitKernel
import Mathlib.Topology.Order.IntermediateValue

namespace FranklV22YZLateActualFitKernel
open Real Set
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV22YZEarlyTangent (A0)

theorem actual_cell_fit_exists {ι : Type*} [Fintype ι]
    (m : ℝ) (w x : ι→ℝ)
    (mp : 0<m) (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc 0 1) (hmean : ∑ i,w i*x i=m)
    : ∃ q∈Icc m 1, ∑ i,w i*bitEntropy (x i)=m*A0 q := by
  let e := ∑ i,w i*bitEntropy (x i)
  let f := fun q : ℝ=>m*bitEntropy q/q
  have m1 : m≤1 := by
    rw [←hmean,←hw1]
    exact Finset.sum_le_sum fun i _=>mul_le_of_le_one_right (hw i) (hx i).2
  have J := FranklV10MaskedBase.bit_entropy_concave.le_map_sum (t:=Finset.univ) (w:=w)
    (p:=x) (fun i _=>hw i) hw1 (fun i _=>hx i)
  simp only [smul_eq_mul,hmean] at J
  have C : ContinuousOn f (Icc m 1) := by
    have E : Continuous bitEntropy := by
      rw [show bitEntropy=binEntropy from funext bitEntropy_eq_bin]
      exact Real.binEntropy_continuous
    exact (continuousOn_const.mul E.continuousOn).div continuousOn_id fun q hq=>ne_of_gt (mp.trans_le hq.1)
  have fm : f m=bitEntropy m := by dsimp [f]; field_simp [mp.ne'] <;> ring
  have f1 : f 1=0 := by simp [f,bitEntropy_eq_bin]
  have Y : e∈Icc (f 1) (f m) := by
    rw [f1,fm]
    refine ⟨Finset.sum_nonneg (fun i _=>mul_nonneg (hw i) ?_),J⟩
    rw [bitEntropy_eq_bin]
    exact binEntropy_nonneg (hx i).1 (hx i).2
  obtain ⟨q,Q,E⟩ := intermediate_value_Icc' m1 C Y
  change f q=e at E
  have q0 : 0<q := mp.trans_le Q.1
  refine ⟨q,Q,?_⟩
  exact E.symm.trans (by unfold f A0; ring)

theorem true_fitted_closed_product {I : Type*} [Fintype I] (t m : ℝ) (w x : I→ℝ)
    (T : t∈Ioc (0:ℝ) 1) (hw : ∀ i,0≤w i) (hx : ∀ i,x i∈Icc 0 1)
    (hm : ∑ i,w i*x i=m) (fit : ∑ i,w i*bitEntropy (x i)=m*A0 t) :
    m^2*A0 (t*t)≤∑ k,w k*(∑ i,w i*bitEntropy (x i*x k)) := by
  by_cases E : t = 1
  · have A : A0 1=0 := by simp [A0,bitEntropy_eq_bin]
    rw [E,mul_one,A,mul_zero]
    refine Finset.sum_nonneg (fun k _=>mul_nonneg (hw k) (Finset.sum_nonneg (fun i _=>mul_nonneg (hw i) ?_)))
    rw [bitEntropy_eq_bin]
    exact binEntropy_nonneg (mul_nonneg (hx i).1 (hx k).1)
      (mul_le_one₀ (hx i).2 (hx k).1 (hx k).2)
  · exact true_independent_fitted_product t m w x ⟨T.1,lt_of_le_of_ne T.2 E⟩ hw hx hm fit

end FranklV22YZLateActualFitKernel
#print axioms FranklV22YZLateActualFitKernel.actual_cell_fit_exists
#print axioms FranklV22YZLateActualFitKernel.true_fitted_closed_product
