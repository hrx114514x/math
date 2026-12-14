import Suite.FranklV22ShiftTwoPointMin
import Suite.FranklV22YZEarlyRawTransfer

namespace FranklV22YZLateSizeBiasedTwoPoint
open Real Set Finset Filter
open scoped Topology BigOperators
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV22ShiftEntropySeries (coef coef_nonneg)
open FranklV22ShiftEntropyClosed (closed_limit)
open FranklV22ShiftEntropyConcave (h)
open FranklV22ShiftMomentConcavity
open FranklV22ShiftExtremeSupport (meanSimplex extreme_no_three)
open FranklV22ShiftExtremeMin (exists_extreme_min)
open FranklV22ShiftTwoPointMin (compact_meanSimplex convex_meanSimplex)

noncomputable def site (x : ℝ) := FranklV22ShiftEntropyConcave.v 0 x/x
noncomputable def shiftedCoef (n : ℕ) := coef (n+1)

private theorem coef_shift_sum (z : ℝ) (n : ℕ) :
    (∑ i∈range (n+1),coef i*z^i)=z*(∑ i∈range n,shiftedCoef i*z^i) := by
  rw [sum_range_succ',Finset.mul_sum]
  have C0 : coef 0=0 := rfl
  simp only [C0,zero_mul,add_zero]
  apply sum_congr rfl
  intro i _
  unfold shiftedCoef
  rw [pow_succ]
  ring

theorem size_biased_pair_limit {x y : ℝ}
    (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1) :
    Tendsto (fun n=>site x+site y-∑ i∈range n,shiftedCoef i*(x*y)^i)
      atTop (𝓝 (A0 (x*y))) := by
  have xy : x*y≤1 := (mul_le_of_le_one_right X.1.le Y.2).trans X.2
  have G := (closed_limit 0 x y X.1.le X.2 Y.1.le Y.2 xy).comp (tendsto_add_atTop_nat 1)
  have H := G.div_const (x*y)
  have E : A0 (x*y)=(h (x*y)-0*(x*y))/(x*y) := by
    unfold A0
    rw [bitEntropy_eq_bin,←FranklV22ShiftLateScalar.h_eq_bin]
    simp
  rw [E]
  convert H using 1
  ext N
  simp only [Function.comp_apply]
  rw [coef_shift_sum]
  unfold site
  field_simp [X.1.ne',Y.1.ne']
  ring

variable {I : Type*} [Fintype I]

noncomputable def normalizedObjective (a : ℝ) (x L p : I→ℝ) :=
  a*(∑ i,∑ j,p i*p j*A0 (x i*x j)) + ∑ i,p i*L i

private theorem weighted_norm_series (a : ℝ) (x L p : I→ℝ)
    (X : ∀ i,x i∈Ioc (0:ℝ) 1) (P : ∑ i,p i=1) :
    Tendsto (fun N=>linearWeighted (fun i=>2*a*site (x i)+L i) p-
        negSquares (fun n=>a*shiftedCoef n) x p N)
      atTop (𝓝 (normalizedObjective a x L p)) := by
  have HP : Tendsto (fun N=>∑ i,∑ j,p i*p j*(site (x i)+site (x j)-
        ∑ n∈range N,shiftedCoef n*(x i*x j)^n)) atTop
        (𝓝 (∑ i,∑ j,p i*p j*A0 (x i*x j))) :=
    tendsto_finset_sum _ (fun i _=>tendsto_finset_sum _
      (fun j _=>tendsto_const_nhds.mul (size_biased_pair_limit (X i) (X j))))
  have H : Tendsto (fun N=>a*(∑ i,∑ j,p i*p j*(site (x i)+site (x j)-
        ∑ n∈range N,shiftedCoef n*(x i*x j)^n))+∑ i,p i*L i)
      atTop (𝓝 (normalizedObjective a x L p)) :=
    (HP.const_mul a).add tendsto_const_nhds
  convert H using 1
  ext N
  have L0 : (∑ i, ∑ j,p i*p j*(site (x i)+site (x j)))=
      (∑ i,p i*site (x i))*(∑ j,p j)+(∑ i,p i)*(∑ j,p j*site (x j)) := by
    rw [sum_mul,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _=>by ring
  have M (n : ℕ) : (∑ i,∑ j,p i*p j*(shiftedCoef n*(x i*x j)^n)) =
      shiftedCoef n*(moment x p n)^2 := by
    unfold moment
    rw [pow_two,mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_pow]
    ring
  have Q : (∑ i,∑ j,p i*p j*(∑ n∈range N,shiftedCoef n*(x i*x j)^n))=
      ∑ n∈range N,shiftedCoef n*(moment x p n)^2 := by
    simp only [mul_sum]
    simp_rw [sum_comm (s := (univ : Finset I)) (t := range N)]
    exact sum_congr rfl fun n _=>M n
  simp only [mul_sub,sum_sub_distrib]
  rw [L0,Q,P]
  have L1 : linearWeighted (fun i=>2*a*site (x i)+L i) p =
      2*a*(∑ i,p i*site (x i))+∑ i,p i*L i := by
    unfold linearWeighted
    rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _=>by ring
  have Q1 : negSquares (fun n=>a*shiftedCoef n) x p N =
      a*(∑ n∈range N,shiftedCoef n*(moment x p n)^2) := by
    unfold negSquares
    rw [mul_sum]
    exact sum_congr rfl fun n _=>by ring
  rw [L1,Q1]
  ring

theorem normalized_pair_concave_actual (a : ℝ) (x L p q : I→ℝ)
    (A : 0≤a) (X : ∀ i,x i∈Ioc (0:ℝ) 1) (P : ∑ i,p i=1) (Q : ∑ i,q i=1)
    {u v : ℝ} (U : 0≤u) (V : 0≤v) (UV : u+v=1) :
    u*normalizedObjective a x L p+v*normalizedObjective a x L q≤
      normalizedObjective a x L (blend u v p q) := by
  have W : ∑ i,blend u v p q i=1 := by
    unfold blend
    simp only [sum_add_distrib,←mul_sum,P,Q,mul_one,UV]
  exact moment_expansion_concave (fun n=>a*shiftedCoef n) x (fun i=>2*a*site (x i)+L i)
    p q (normalizedObjective a x L) U V UV (fun n=>mul_nonneg A (coef_nonneg _))
    (weighted_norm_series a x L p X P) (weighted_norm_series a x L q X Q)
    (weighted_norm_series a x L (blend u v p q) X W)

theorem true_S29_two_atom_reduction [DecidableEq I] (a e : ℝ) (x L p : I→ℝ)
    (A : 0≤a) (X : ∀ i,x i∈Ioc (0:ℝ) 1)
    (P : p∈meanSimplex (fun i=>A0 (x i)) e) :
    ∃ q∈meanSimplex (fun i=>A0 (x i)) e, (univ.filter (fun i=>0<q i)).card≤2 ∧
      ∀ r∈meanSimplex (fun i=>A0 (x i)) e, normalizedObjective a x L q≤normalizedObjective a x L r := by
  let y (i : I) := A0 (x i)
  have con : ConcaveOn ℝ (meanSimplex y e) (normalizedObjective a x L) := by
    refine ⟨convex_meanSimplex y e,?_⟩
    intro q hq r hr u v U V UV
    change u*normalizedObjective a x L q+v*normalizedObjective a x L r≤
      normalizedObjective a x L (blend u v q r)
    exact normalized_pair_concave_actual a x L q r A X hq.2.1 hr.2.1 U V UV
  have hC : Continuous (normalizedObjective a x L) := by unfold normalizedObjective; fun_prop
  obtain ⟨q,hq,minq⟩ := exists_extreme_min (compact_meanSimplex y e) ⟨p,P⟩ hC con
  refine ⟨q,extremePoints_subset hq,?_,minq⟩
  by_contra hn
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp (lt_of_not_ge hn)
  exact extreme_no_three y q e hq hij hik hjk (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2

end FranklV22YZLateSizeBiasedTwoPoint
#print axioms FranklV22YZLateSizeBiasedTwoPoint.true_S29_two_atom_reduction
