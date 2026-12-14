import Suite.FranklV22YZLateSizeBiasedTwoPoint

namespace FranklV22YZLatePairTailSeries
open Real Set Finset Filter
open scoped Topology BigOperators
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateSizeBiasedTwoPoint
open FranklV22ShiftEntropySeries (coef_nonneg)
private noncomputable def seriesPart (z : ℝ) (n : ℕ) :=
  ∑ i∈range n,shiftedCoef i*z^i

theorem S29_mixed_entropy_tail_pair {x y : ℝ} (X : x∈Set.Ioc (0:ℝ) 1) (Y : y∈Set.Ioc (0:ℝ) 1) :
    A0 x+(A0 (y*y)-1)/2≤A0 (x*y) := by
  have U : (1:ℝ)∈Set.Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  have L := size_biased_pair_limit X U
  simp only [mul_one] at L
  have H := (L.add (((size_biased_pair_limit Y Y).sub (tendsto_const_nhds (x:=(1:ℝ)))).div_const 2))
  refine le_of_tendsto_of_tendsto H (size_biased_pair_limit X Y) (Filter.Eventually.of_forall (fun n=>?_))
  change site x+site 1-seriesPart x n+(site y+site y-seriesPart (y*y) n-1)/2≤
    site x+site y-seriesPart (x*y) n
  have S : site 1=1/2 := by norm_num [site,FranklV22ShiftEntropyConcave.v]
  have P : seriesPart (x*y) n≤seriesPart x n := by
    unfold seriesPart
    exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg X.1.le Y.1.le) (mul_le_of_le_one_right X.1.le Y.2) i) (coef_nonneg _)
  have Q : 0≤seriesPart (y*y) n := by
    unfold seriesPart
    exact sum_nonneg fun i _=>mul_nonneg (coef_nonneg _) (pow_nonneg (mul_nonneg Y.1.le Y.1.le) _)
  linarith only [S,P,Q]

theorem S29_two_atom_tail_lower {x y w : ℝ} (X : x∈Set.Ioc (0:ℝ) 1) (Y : y∈Set.Ioc (0:ℝ) 1)
    (W : w∈Set.Icc (0:ℝ) 1) :
    2*w*A0 x+(1-w)*A0 (y*y)-w≤
      w^2*A0 (x*x)+2*w*(1-w)*A0 (x*y)+(1-w)^2*A0 (y*y) := by
  have E := S29_mixed_entropy_tail_pair X X
  have F := S29_mixed_entropy_tail_pair X Y
  have H := mul_le_mul_of_nonneg_left E (sq_nonneg w)
  have J := mul_le_mul_of_nonneg_left F (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) W.1) (sub_nonneg.mpr W.2))
  linear_combination 2*H+J

theorem S29_mixed_kernel_gap {x y : ℝ} (X : x∈Set.Ioc (0:ℝ) 1) (Y : y∈Set.Ioc (0:ℝ) 1) :
    (x-y)^2/2≤2*A0 (x*y)-A0 (x*x)-A0 (y*y) := by
  have H := (((size_biased_pair_limit X Y).const_mul (2:ℝ)).sub
    (size_biased_pair_limit X X)).sub (size_biased_pair_limit Y Y)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds H ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  change (x-y)^2/2 ≤ 2*(site x+site y-seriesPart (x*y) n)-
    (site x+site x-seriesPart (x*x) n)-(site y+site y-seriesPart (y*y) n)
  have E : 2*(site x+site y-seriesPart (x*y) n)-
      (site x+site x-seriesPart (x*x) n)-(site y+site y-seriesPart (y*y) n)=
      ∑ i∈range n,shiftedCoef i*(x^i-y^i)^2 := by
    unfold seriesPart
    rw [show 2*(site x+site y-(∑ i∈range n,shiftedCoef i*(x*y)^i))-
      (site x+site x-(∑ i∈range n,shiftedCoef i*(x*x)^i))-
      (site y+site y-(∑ i∈range n,shiftedCoef i*(y*y)^i))=
      (∑ i∈range n,shiftedCoef i*(x*x)^i)+(∑ i∈range n,shiftedCoef i*(y*y)^i)-
      2*(∑ i∈range n,shiftedCoef i*(x*y)^i) by ring]
    simp only [mul_sum, ←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [mul_pow]
    ring
  rw [E]
  have C : shiftedCoef 1=1/2 := by
    unfold shiftedCoef FranklV22ShiftEntropySeries.coef
    norm_num
  have J := single_le_sum (s:=range n)
    (f:=fun i=>shiftedCoef i*(x^i-y^i)^2)
    (fun i _=>mul_nonneg (coef_nonneg _) (sq_nonneg _))
    (mem_range.mpr (lt_of_lt_of_le (by decide : 1<2) hn))
  dsimp only at J
  rw [C,pow_one,pow_one] at J
  simpa only [div_eq_mul_inv,one_mul,mul_comm (2:ℝ)⁻¹] using J

end FranklV22YZLatePairTailSeries
#print axioms FranklV22YZLatePairTailSeries.S29_two_atom_tail_lower
#print axioms FranklV22YZLatePairTailSeries.S29_mixed_kernel_gap
