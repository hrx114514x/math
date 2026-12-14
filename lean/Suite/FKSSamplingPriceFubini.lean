import Suite.FKSSamplingPriceIntegralSum

namespace FKS
open MeasureTheory
open scoped BigOperators
noncomputable section

private theorem intervals_finset_sum_function {I : Type*} (S : Finset I)
    {u v : ℝ} (F : I→ℝ→ℝ) (hI : ∀ i∈S,IntervalIntegrable (F i) volume u v) :
    IntervalIntegrable (fun t=>∑ i∈S,F i t) volume u v := by
  have HSum : (∑ i∈S,F i) = (fun t : ℝ=>∑ i∈S,F i t) := by
    funext t
    exact Finset.sum_apply t S F
  rw [← HSum]
  exact IntervalIntegrable.sum (μ:=volume) (a:=u) (b:=v) (f:=F) S hI

theorem interval_double_sum_integrable {I J : Type*} [Fintype I] [Fintype J] {u v : ℝ}
    (F : I→J→ℝ→ℝ) (hI : ∀ i j,IntervalIntegrable (F i j) volume u v) :
    IntervalIntegrable (fun t=>∑ i,∑ j,F i j t) volume u v :=
  intervals_finset_sum_function Finset.univ (fun i t=>∑ j,F i j t)
    (fun i _=>intervals_finset_sum_function Finset.univ (F i) (fun j _=>hI i j))

theorem interval_double_sum_fubini {I J : Type*} [Fintype I] [Fintype J] {u v : ℝ}
    (F : I→J→ℝ→ℝ) (hI : ∀ i j,IntervalIntegrable (F i j) volume u v) :
    (∫ t in u..v,∑ i,∑ j,F i j t)=∑ i,∑ j,∫ t in u..v,F i j t := by
  rw [intervalIntegral.integral_finset_sum
    (s:=Finset.univ) (f:=fun i t=>∑ j,F i j t)
    (fun i _ => intervals_finset_sum_function Finset.univ (F i) (fun j _=>hI i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact intervalIntegral.integral_finset_sum (s:=Finset.univ) (f:=F i) (fun j _=>hI i j)

#print axioms interval_double_sum_fubini
end
end FKS
