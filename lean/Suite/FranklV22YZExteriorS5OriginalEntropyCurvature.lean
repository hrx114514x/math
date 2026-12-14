import Suite.FranklV22YZB19PhysicalJensen
import Suite.FranklV22YZExteriorS5ActualOrientationCounting

namespace FranklV22YZExteriorS5OriginalEntropyCurvature
open Real Set Filter Finset
open scoped Topology BigOperators

noncomputable def entropyWeight (u : ℝ) : ℝ :=
  if u≤1/2 then 1/4 else u*(1-u)

theorem entropyWeight_pos {u : ℝ} (U : u∈Ico (0:ℝ) 1) : 0<entropyWeight u := by
  unfold entropyWeight
  split
  · norm_num
  · next A =>
    exact mul_pos (by linarith only [A]) (sub_pos.mpr U.2)

theorem entropyWeight_upper_product {u x : ℝ} (U : u∈Ico (0:ℝ) 1) (X : x∈Icc u 1) :
    x*(1-x)≤entropyWeight u := by
  unfold entropyWeight
  split
  · nlinarith only [sq_nonneg (x-1/2)]
  · next A =>
    have L : 0≤(x-u)*(x+u-1) :=
      mul_nonneg (sub_nonneg.mpr X.1) (by linarith only [A,X.1])
    nlinarith only [L]

noncomputable def compensatedEntropy (u x : ℝ) : ℝ :=
  binEntropy x+(1/(2*entropyWeight u))*x^2

noncomputable def compDeriv (u x : ℝ) : ℝ :=
  log (1-x)-log x+(1/entropyWeight u)*x

theorem compEntropy_deriv (u : ℝ) {x : ℝ} (X : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (compensatedEntropy u) (compDeriv u x) x := by
  unfold compensatedEntropy compDeriv
  have D := ((hasDerivAt_id x).pow 2).const_mul (1/(2*entropyWeight u))
  convert (hasDerivAt_binEntropy X.1.ne' X.2.ne).add D using 1 <;> simp <;> ring

theorem compEntropy_second (u : ℝ) {x : ℝ} (X : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (compensatedEntropy u))
       (1/entropyWeight u-1/(x*(1-x))) x := by
  have Log : HasDerivAt (fun z : ℝ=>log (1-z)) (-(1-x)⁻¹) x := by
    convert (hasDerivAt_log (sub_pos.mpr X.2).ne').comp x
      ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)) using 1 <;> simp <;> ring
  have H : HasDerivAt (compDeriv u) (1/entropyWeight u-1/(x*(1-x))) x := by
    unfold compDeriv
    convert (Log.sub (hasDerivAt_log X.1.ne')).add
      ((hasDerivAt_id x).const_mul (1/entropyWeight u)) using 1
    simp
    field_simp [X.1.ne',(sub_pos.mpr X.2).ne']
    <;> ring
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds X.1 X.2] with t T
  exact (compEntropy_deriv u T).deriv

/-- Real endpoint-valid quadratic entropy compensation, with the exact
source improvement when the union-absence posterior exceeds one half. -/
theorem original_S5_entropy_compensation {u : ℝ} (U : u∈Ico (0:ℝ) 1) :
    ConcaveOn ℝ (Icc u 1) (compensatedEntropy u) := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
  · unfold compensatedEntropy
    exact (binEntropy_continuous.add (continuous_const.mul (continuous_id.pow 2))).continuousOn
  · rw [interior_Icc]
    exact fun x X=>(compEntropy_deriv u ⟨U.1.trans_lt X.1,X.2⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun x X=>(compEntropy_second u ⟨U.1.trans_lt X.1,X.2⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x X
    rw [show deriv^[2] (compensatedEntropy u) x=deriv (deriv (compensatedEntropy u)) x from rfl,
        (compEntropy_second u ⟨U.1.trans_lt X.1,X.2⟩).deriv]
    apply sub_nonpos.mpr
    exact one_div_le_one_div_of_le (mul_pos (U.1.trans_lt X.1) (sub_pos.mpr X.2))
      (entropyWeight_upper_product U ⟨X.1.le,X.2.le⟩)

/-- Exact grouped quadratic retention. The sum of squared increments
is the genuine finite sum, so this can be converted to within-group
orientation pairs without any sampling premise. -/
theorem original_S5_grouped_entropy_lower {I : Type*} [Fintype I] {u : ℝ}
    (U : u∈Ico (0:ℝ) 1) (x : I→ℝ) (X : ∀ i,0≤x i) (C : u+∑ i,x i≤1) :
    let m := ∑ i,x i
    binEntropy (u+m)-binEntropy u +
       (1/(2*entropyWeight u))*(m^2-∑ i,(x i)^2) ≤
      ∑ i,(binEntropy (u+x i)-binEntropy u) := by
  classical
  dsimp only
  let m := ∑ i,x i
  let F := compensatedEntropy u
  let c := 1/(2*entropyWeight u)
  have M0 : 0≤m := sum_nonneg (fun i _=>X i)
  by_cases M : m=0
  · have Z (i : I) : x i=0 :=
      le_antisymm ((single_le_sum (s:=univ) (fun i _=>X i) (mem_univ i)).trans_eq M) (X i)
    change binEntropy (u+m)-binEntropy u+c*(m^2-∑ i,(x i)^2) ≤ _
    simp [M,Z]
  have MP : 0<m := lt_of_le_of_ne M0 (Ne.symm M)
  have U0 : u∈Icc u 1 := ⟨le_rfl,U.2.le⟩
  have U1 : u+m∈Icc u 1 := ⟨le_add_of_nonneg_right M0,C⟩
  have H (i : I) : (x i/m)*(F (u+m)-F u)≤F (u+x i)-F u := by
    let a := x i/m
    have A0 : 0≤a := div_nonneg (X i) M0
    have A1 : a≤1 := (div_le_one MP).2
      (single_le_sum (s:=univ) (fun i _=>X i) (mem_univ i))
    have T := (original_S5_entropy_compensation U).2 U0 U1 (sub_nonneg.mpr A1) A0 (by ring : 1-a+a=1)
    have E : (1-a)*u+a*(u+m)=u+x i := by
      have J : a*m=x i := div_mul_cancel₀ _ M
      nlinarith only [J]
    simp only [smul_eq_mul] at T
    change (1-a)*F u+a*F (u+m)≤F ((1-a)*u+a*(u+m)) at T
    rw [E] at T
    nlinarith only [T]
  have Sum := sum_le_sum (s:=univ) (fun i _=>H i)
  rw [←sum_mul,←sum_div,show (∑ i,x i)=m from rfl,div_self M,one_mul] at Sum
  change F (u+m)-F u≤∑ i,(F (u+x i)-F u) at Sum
  have D (z : ℝ) : F (u+z)-F u=binEntropy (u+z)-binEntropy u+c*(2*u*z+z^2) := by
    unfold F compensatedEntropy c
    ring
  simp_rw [D] at Sum
  have E : (∑ i,c*(2*u*x i+(x i)^2))=c*(2*u*m+∑ i,(x i)^2) := by
    simp_rw [mul_add,sum_add_distrib,←mul_sum]
    ring
  rw [sum_add_distrib,E] at Sum
  nlinarith only [Sum]

end FranklV22YZExteriorS5OriginalEntropyCurvature
#print axioms FranklV22YZExteriorS5OriginalEntropyCurvature.original_S5_grouped_entropy_lower
