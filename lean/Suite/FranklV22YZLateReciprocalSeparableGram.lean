import Suite.FranklV22YZLateSizeBiasedTwoPoint
import Mathlib.Analysis.MeanInequalitiesPow

namespace FranklV22YZLateReciprocalSeparableGram
open Real Set Finset Filter
open scoped Topology BigOperators
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateSizeBiasedTwoPoint (site shiftedCoef size_biased_pair_limit)
open FranklV22ShiftEntropySeries (coef_nonneg)

variable {I : Type*} [Fintype I]

noncomputable def model (x y : ℝ) (N : ℕ) :=
  site x+site y-∑ n∈range N,shiftedCoef n*(x*y)^n

theorem moment_based_separable_gram (p x : I→ℝ) {m : ℝ}
    (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Set.Ioc (0:ℝ) 1)
    (M : m∈Set.Ioc (0:ℝ) 1)
    (W : ∀ n:ℕ,m^n≤∑ i,p i*(x i)^n) :
    (∑ i,p i*A0 (x i))+(∑ j,p j*A0 (m*x j))-A0 m≤
      ∑ i,∑ j,p i*p j*A0 (x i*x j) := by
  have U : (1:ℝ)∈Set.Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  have H1 : Tendsto (fun N=>∑ i,p i*model (x i) 1 N) atTop (𝓝 (∑ i,p i*A0 (x i))) := by
    apply tendsto_finset_sum
    intro i _
    simpa only [model,mul_one] using (size_biased_pair_limit (X i) U).const_mul (p i)
  have H2 : Tendsto (fun N=>∑ j,p j*model m (x j) N) atTop (𝓝 (∑ j,p j*A0 (m*x j))) :=
    tendsto_finset_sum _ fun j _=>(size_biased_pair_limit M (X j)).const_mul (p j)
  have H3 : Tendsto (fun N=>model m 1 N) atTop (𝓝 (A0 m)) := by
    simpa only [model,mul_one] using size_biased_pair_limit M U
  have H4 : Tendsto (fun N=>∑ i,∑ j,p i*p j*model (x i) (x j) N) atTop
      (𝓝 (∑ i,∑ j,p i*p j*A0 (x i*x j))) :=
    tendsto_finset_sum _ fun i _=>tendsto_finset_sum _ fun j _=>
      (size_biased_pair_limit (X i) (X j)).const_mul (p i*p j)
  refine le_of_tendsto_of_tendsto ((H1.add H2).sub H3) H4 (Eventually.of_forall fun N=>?_ )
  have point (i j : I) : model (x i) (x j) N-model (x j) 1 N-model m (x i) N+model m 1 N =
      ∑ n∈range N,shiftedCoef n*(1-(x i)^n)*((x j)^n-m^n) := by
    unfold model
    simp only [mul_one,mul_pow]
    have Z : (site (x i)+site (x j) - ∑ n∈range N,shiftedCoef n*((x i)^n*(x j)^n))-
        (site (x j)+site 1 - ∑ n∈range N,shiftedCoef n*(x j)^n)-
        (site m+site (x i) - ∑ n∈range N,shiftedCoef n*(m^n*(x i)^n))+
        (site m+site 1 - ∑ n∈range N,shiftedCoef n*m^n) =
        ((∑ n∈range N,shiftedCoef n*(x j)^n)+(∑ n∈range N,shiftedCoef n*(m^n*(x i)^n)))-
        ((∑ n∈range N,shiftedCoef n*((x i)^n*(x j)^n))+(∑ n∈range N,shiftedCoef n*m^n)) := by ring
    rw [Z,←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    ring
  have row (i : I) : 0≤∑ j,p j*(model (x i) (x j) N-model (x j) 1 N-model m (x i) N+model m 1 N) := by
    simp_rw [point, mul_sum]
    rw [sum_comm]
    apply sum_nonneg
    intro n _
    have A : 0≤shiftedCoef n*(1-(x i)^n) := mul_nonneg (coef_nonneg _)
      (sub_nonneg.mpr (pow_le_one₀ (X i).1.le (X i).2))
    have B : 0≤∑ j,p j*((x j)^n-m^n) := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,S,one_mul]
      exact sub_nonneg.mpr (W n)
    have E : (∑ j,p j*(shiftedCoef n*(1-(x i)^n)*((x j)^n-m^n)))=
        (shiftedCoef n*(1-(x i)^n))*(∑ j,p j*((x j)^n-m^n)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [E]
    exact mul_nonneg A B
  have total := sum_nonneg (s:=univ) (fun i _=>mul_nonneg (P i) (row i))
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul, S,one_mul] at total
  simp only [mul_sum,←mul_assoc] at total
  change (∑ i,p i*model (x i) 1 N)+(∑ j,p j*model m (x j) N)-model m 1 N≤_
  linarith only [total]

theorem physical_reciprocal_gives_rate_mean (p x : I→ℝ) {m : ℝ}
    (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Set.Ioc (0:ℝ) 1)
    (R : m*(∑ i,p i*(x i)⁻¹)≤1) : m≤∑ i,p i*x i := by
  let a (i : I) := sqrt (p i)*sqrt (x i)
  let b (i : I) := sqrt (p i)/sqrt (x i)
  have ab (i : I) : a i*b i=p i := by
    unfold a b
    calc
      _ = (sqrt (p i))^2 := by field_simp [(sqrt_pos.mpr (X i).1).ne'] <;> ring
      _ = _ := sq_sqrt (P i)
  have aa (i : I) : (a i)^2=p i*x i := by
    unfold a
    rw [mul_pow,sq_sqrt (P i),sq_sqrt (X i).1.le]
  have bb (i : I) : (b i)^2=p i*(x i)⁻¹ := by
    unfold b
    rw [div_pow,sq_sqrt (P i),sq_sqrt (X i).1.le,div_eq_mul_inv]
  have T := sum_mul_sq_le_sq_mul_sq (univ : Finset I) a b
  simp only [ab,aa,bb,S,one_pow] at T
  have R0 : 0≤∑ i,p i*(x i)⁻¹ :=
    sum_nonneg fun i _=>mul_nonneg (P i) (inv_nonneg.mpr (X i).1.le)
  have Rp : 0<∑ i,p i*(x i)⁻¹ := by
    rcases R0.eq_or_lt with z|z
    · rw [←z,mul_zero] at T
      norm_num at T
    · exact z
  exact (mul_le_mul_right Rp).mp (R.trans T)

theorem actual_physical_separable_gram (p x : I→ℝ) {m : ℝ}
    (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Set.Ioc (0:ℝ) 1)
    (M : m∈Set.Ioc (0:ℝ) 1) (R : m*(∑ i,p i*(x i)⁻¹)≤1) :
    (∑ i,p i*A0 (x i))+(∑ j,p j*A0 (m*x j))-A0 m≤
      ∑ i,∑ j,p i*p j*A0 (x i*x j) := by
  apply moment_based_separable_gram p x P S X M
  intro n
  exact (pow_le_pow_left₀ M.1.le (physical_reciprocal_gives_rate_mean p x P S X R) n).trans
    (pow_arith_mean_le_arith_mean_pow univ p x (fun i _=>P i) S (fun i _=>(X i).1.le) n)
end FranklV22YZLateReciprocalSeparableGram
#print axioms FranklV22YZLateReciprocalSeparableGram.actual_physical_separable_gram
