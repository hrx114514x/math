import Suite.FranklV22YZLateActualPairDerivative
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace FranklV22YZLateActualPriceBranchDerivative
open Real Set Filter
open scoped Topology
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklV22YZLateActualPairDerivative (coordDerivative)
open FranklV22YZLateTwoRootPrice (price twoBranch)
open FranklV22YZLateOuterPairBoxes (atomicSite)

noncomputable def rateDifference (k x : ℝ) := A0 (x*x)-k
noncomputable def rateDifferenceDeriv (x : ℝ) := 2*x*coordDerivative (x*x)

theorem rateDifference_hasDerivAt {x k : ℝ} (X : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (rateDifference k) (rateDifferenceDeriv x) x := by
  have xx : x*x∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos X.1 X.1,(mul_le_of_le_one_right X.1.le X.2.le).trans_lt X.2⟩
  have U : HasDerivAt (fun z : ℝ=>z*z) (x+x) x := by
    simpa only [id_eq,one_mul,mul_one] using (hasDerivAt_id x).mul (hasDerivAt_id x)
  have Q := ((A0_derivative _ xx).comp x (h:=fun z : ℝ=>z*z) U).sub_const k
  convert Q using 1
  unfold rateDifferenceDeriv coordDerivative
  ring

theorem price_rate_constrained_hasDerivAt {x k m a : ℝ} (X : x∈Ioo (0:ℝ) 1)
    (M : 0<m) (A : 0<a) (C : (x/m)^2*rateDifference k x<a^2) :
    HasDerivAt (fun t=>price (t/m) (rateDifference k t) a)
      ((rateDifference k x+x*rateDifferenceDeriv x)/m-a^2*m/x^2) x := by
  have Z := rateDifference_hasDerivAt (k:=k) X
  have I := hasDerivAt_id x
  have U := I.div_const m
  have Q := (hasDerivAt_const x (a^2*m)).div I X.1.ne'
  have H := (U.mul Z).add Q
  have B : HasDerivAt (fun t=>(t/m)*rateDifference k t+a^2*m/t)
      ((rateDifference k x+x*rateDifferenceDeriv x)/m-a^2*m/x^2) x := by
    convert H using 1
    simp only [id_eq,one_mul,mul_one,zero_mul,zero_sub]
    ring
  apply B.congr_of_eventuallyEq
  have K := (U.pow 2).continuousAt.mul Z.continuousAt
  have Hlt : ∀ᶠ t in 𝓝 x, (t/m)^2*rateDifference k t<a^2 :=
    K.eventually_lt continuousAt_const C
  filter_upwards [Hlt,eventually_gt_nhds X.1] with t T tx
  unfold price
  rw [if_neg]
  · have E : a^2/(t/m)=a^2*m/t := by field_simp [M.ne',tx.ne'] <;> ring
    rw [E]
  · intro P
    have L := pow_le_pow_left₀ A.le P.2 2
    rw [mul_pow,sq_sqrt P.1.le] at L
    exact (not_lt_of_ge L) T

theorem price_rate_free_hasDerivAt {x k m a : ℝ} (X : x∈Ioo (0:ℝ) 1)
    (M : 0<m) (A : 0<a) (D : 0<rateDifference k x)
    (C : a^2<(x/m)^2*rateDifference k x) :
    HasDerivAt (fun t=>price (t/m) (rateDifference k t) a)
      (a*rateDifferenceDeriv x/sqrt (rateDifference k x)) x := by
  have Z := rateDifference_hasDerivAt (k:=k) X
  have U := (hasDerivAt_id x).div_const m
  have H := (Z.sqrt D.ne').const_mul (2*a)
  have Q : HasDerivAt (fun t=>2*a*sqrt (rateDifference k t))
      (a*rateDifferenceDeriv x/sqrt (rateDifference k x)) x := by
    convert H using 1
    field_simp [(sqrt_ne_zero'.mpr D)] <;> ring
  apply Q.congr_of_eventuallyEq
  have K := (U.pow 2).continuousAt.mul Z.continuousAt
  have Hgt : ∀ᶠ t in 𝓝 x, a^2<(t/m)^2*rateDifference k t :=
    continuousAt_const.eventually_lt K C
  have Hd : ∀ᶠ t in 𝓝 x, 0<rateDifference k t :=
    continuousAt_const.eventually_lt Z.continuousAt D
  filter_upwards [Hgt,Hd,eventually_gt_nhds X.1] with t T Dt tx
  have J : a≤(t/m)*sqrt (rateDifference k t) := by
    by_contra! L
    have PP : 0≤(t/m)*sqrt (rateDifference k t) :=
      mul_nonneg (div_nonneg tx.le M.le) (sqrt_nonneg _)
    have XX := mul_pos (sub_pos.mpr L) (add_pos_of_pos_of_nonneg A PP)
    have SQ : ((t/m)*sqrt (rateDifference k t))^2<a^2 := by nlinarith only [XX]
    rw [mul_pow,sq_sqrt Dt.le] at SQ
    exact (not_lt_of_ge T.le) SQ
  unfold price
  rw [if_pos ⟨Dt,J⟩]

theorem original_atomic_site_hasDerivAt {α γ m k τ δ β η x F' : ℝ}
    (X : x∈Ioo (0:ℝ) 1)
    (H : HasDerivAt (fun t=>twoBranch (t/m) (rateDifference k t) τ 0.09 δ m) F' x) :
    HasDerivAt (atomicSite α γ m k τ δ β η)
      (α*rateDifferenceDeriv x+γ*F'-β*coordDerivative x-η*m/x^2) x := by
  have D : HasDerivAt (fun y=>A0 (y*y)) (rateDifferenceDeriv x) x := by
    simpa only [rateDifference,sub_add_cancel] using (rateDifference_hasDerivAt (k:=k) X).add_const k
  have Q := ((hasDerivAt_const x (η*m)).div (hasDerivAt_id x) X.1.ne')
  have W := ((((D.const_mul α).add (H.const_mul γ)).sub ((A0_derivative x X).const_mul β)).add Q)
  convert W using 1 <;> simp only [coordDerivative,id_eq,zero_mul,zero_sub,mul_one,neg_div] <;> ring

end FranklV22YZLateActualPriceBranchDerivative
#print axioms FranklV22YZLateActualPriceBranchDerivative.price_rate_constrained_hasDerivAt
#print axioms FranklV22YZLateActualPriceBranchDerivative.price_rate_free_hasDerivAt
#print axioms FranklV22YZLateActualPriceBranchDerivative.original_atomic_site_hasDerivAt
