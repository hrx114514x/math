import Suite.RankV10AffineJetInterpolation
import Suite.RankV10HomogeneousThreeVariableDimension

open scoped BigOperators
namespace PPTRank
open MvPolynomial
set_option maxHeartbeats 2000000

/-- The exact ideal filtration at the affine origin is by total order;
not just an inclusion or an evaluation vanishing statement. -/
noncomputable def affineOrderIdeal {σ : Type*} (k : ℕ) : Ideal (MvPolynomial σ ℂ) where
  carrier := {p | ∀ e, e.degree < k → p.coeff e = 0}
  zero_mem' := by simp
  add_mem' hp hq := by
    intro e he
    rw [coeff_add,hp e he,hq e he,add_zero]
  smul_mem' r p hp := by
    classical
    intro e he
    rw [smul_eq_mul,coeff_mul]
    apply Finset.sum_eq_zero
    intro uv huv
    have h := Finset.mem_antidiagonal.mp huv
    have h0 := congrArg Finsupp.degree h
    rw [Finsupp.degree_add] at h0
    rw [hp uv.2 (by omega),mul_zero]

theorem affine_order_ideal_eq_origin_point_power {σ : Type*} (k : ℕ) :
    (affineOrderIdeal k : Ideal (MvPolynomial σ ℂ)) =
      (affineJetPointIdeal (0:σ → ℂ))^k := by
  classical
  let m := affineJetPointIdeal (0:σ → ℂ)
  have hx (i : σ) : X i ∈ m := by change MvPolynomial.eval 0 (X i) = 0; simp
  apply le_antisymm
  · intro p hp
    rw [as_sum p]
    apply Submodule.sum_mem
    intro e he
    have hd : k ≤ e.degree := by
      by_contra! h
      exact (mem_support_iff.mp he) (hp e h)
    have hprod : (∏ i ∈ e.support, (X i : MvPolynomial σ ℂ)^e i) ∈ m^e.degree := by
      have h := Ideal.prod_mem_prod (s := e.support) (I := fun i : σ => m^e i)
        (x := fun i => (X i : MvPolynomial σ ℂ)^e i)
        (fun i _ => Ideal.pow_mem_pow (hx i) (e i))
      simpa only [← Finset.prod_pow_eq_pow_sum,Finsupp.degree,Finsupp.sum] using h
    rw [monomial_eq]
    exact (Ideal.pow_le_pow_right hd) ((m^e.degree).mul_mem_left _ hprod)
  · induction k with
    | zero =>
      rw [pow_zero]
      intro p _
      change ∀ e : σ →₀ ℕ, e.degree < 0 → _
      omega
    | succ k ih =>
      rw [pow_succ]
      apply Ideal.mul_le.mpr
      intro p hp q hq
      have hq0 : q.coeff 0 = 0 := by
        change MvPolynomial.eval (0:σ → ℂ) q = 0 at hq
        simpa [eval_zero,constantCoeff_eq] using hq
      change ∀ e : σ →₀ ℕ, e.degree < k+1 → _
      intro e he
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro uv huv
      have heq := Finset.mem_antidiagonal.mp huv
      have hd := congrArg Finsupp.degree heq
      rw [Finsupp.degree_add] at hd
      by_cases hu : uv.1.degree < k
      · rw [ih hp _ hu,zero_mul]
      · have hzero : uv.2.degree = 0 := by omega
        have hzero' : uv.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp hzero
        rw [hzero',hq0,mul_zero]

#print axioms affine_order_ideal_eq_origin_point_power
end PPTRank
