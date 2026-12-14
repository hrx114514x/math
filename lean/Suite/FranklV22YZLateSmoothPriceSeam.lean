import Suite.FranklV22YZLateActualPriceBranchDerivative

namespace FranklV22YZLateSmoothPriceSeam
open Real Set Filter Asymptotics
open scoped Topology
open FranklV22YZLateActualPriceBranchDerivative
open FranklV22YZLateTwoRootPrice (price)

theorem hasDerivAt_ite_of_same_tangent {f g : ℝ→ℝ} {x d : ℝ}
    (c : ℝ→Prop) [DecidablePred c] (efg : f x=g x)
    (F : HasDerivAt f d x) (G : HasDerivAt g d x) :
    HasDerivAt (fun t=>if c t then f t else g t) d x := by
  rw [hasDerivAt_iff_isLittleO] at F G ⊢
  apply IsLittleO.of_bound
  intro ε ε0
  filter_upwards [F.bound ε0,G.bound ε0] with t Ft Gt
  have E : (if c x then f x else g x)=f x := by split <;> simp_all
  by_cases C : c t
  · simpa only [if_pos C,E] using Ft
  · simpa [C,efg] using Gt

theorem actual_price_seam_hasDerivAt {x k m a : ℝ} (X : x∈Ioo (0:ℝ) 1)
    (M : 0<m) (A : 0<a) (D : 0<rateDifference k x)
    (seam : (x/m)*sqrt (rateDifference k x)=a) :
    HasDerivAt (fun t=>price (t/m) (rateDifference k t) a)
      ((x/m)*rateDifferenceDeriv x) x := by
  let f := fun t : ℝ=>2*a*sqrt (rateDifference k t)
  let g := fun t : ℝ=>(t/m)*rateDifference k t+a^2/(t/m)
  have U := (hasDerivAt_id x).div_const m
  have Z := rateDifference_hasDerivAt (k:=k) X
  have nd : sqrt (rateDifference k x)≠0 := (sqrt_pos.2 D).ne'
  have v : (x/m)≠0 := (div_pos X.1 M).ne'
  have ff : HasDerivAt f (a*rateDifferenceDeriv x/sqrt (rateDifference k x)) x := by
    have T := (Z.sqrt D.ne').const_mul (2*a)
    convert T using 1
    field_simp [nd] <;> ring
  have gg : HasDerivAt g
    ((1/m)*rateDifference k x+(x/m)*rateDifferenceDeriv x +
      (0*(x/m)-a^2*(1/m))/(x/m)^2) x := by
    have T := (U.mul Z).add ((hasDerivAt_const x (a^2)).div U v)
    simpa only [id_eq] using T
  have sq : (sqrt (rateDifference k x))^2=rateDifference k x := sq_sqrt D.le
  have p : a^2=(x/m)^2*rateDifference k x := by rw [←seam,mul_pow,sq]
  have Ef : a*rateDifferenceDeriv x/sqrt (rateDifference k x)=(x/m)*rateDifferenceDeriv x := by
    rw [←seam]
    field_simp [nd]
    <;> ring
  have Eg : (1/m)*rateDifference k x+(x/m)*rateDifferenceDeriv x +
      (0*(x/m)-a^2*(1/m))/(x/m)^2=(x/m)*rateDifferenceDeriv x := by
    rw [p]
    field_simp [X.1.ne',M.ne'] <;> ring
  have Ev : f x=g x := by
    dsimp [f,g]
    calc
      2*a*sqrt (rateDifference k x) = 2*(x/m)*(sqrt (rateDifference k x))^2 := by
        rw [←seam]
        ring
      _ = 2*(x/m)*rateDifference k x := by rw [sq]
      _ = (x/m)*rateDifference k x+a^2/(x/m) := by
        rw [p]
        field_simp [X.1.ne',M.ne']
        <;> ring
  rw [Ef] at ff
  rw [Eg] at gg
  exact hasDerivAt_ite_of_same_tangent (fun t=>0<rateDifference k t ∧
    a≤(t/m)*sqrt (rateDifference k t)) Ev ff gg

end FranklV22YZLateSmoothPriceSeam
#print axioms FranklV22YZLateSmoothPriceSeam.actual_price_seam_hasDerivAt
