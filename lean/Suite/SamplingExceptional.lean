import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! The exceptional-weight step at the start of the price-level integration
in the FKS sampling draft (§5), and the uniform no-gain input that results
at every threshold at least the lower cutoff. -/

namespace LeanSuite.SamplingProgress
open scoped BigOperators

theorem exceptional_mass_of_price_cap {J : Type*} [Fintype J] (w x : J → ℝ)
    {mu lam xi : ℝ} (hw : ∀ j, 0 ≤ w j) (hnorm : ∑ j, w j = 1)
    (hmean : ∑ j, w j*x j = mu) (hlam : 0 ≤ lam) (hxi : 0 < xi)
    (hcap : ∀ j, x j ≤ mu+lam) :
    ∑ j ∈ Finset.univ.filter (fun j => x j < mu-xi/2), w j ≤ 2*lam/xi := by
  let up (j : J) := max (x j - mu) 0
  let down (j : J) := max (mu - x j) 0
  have hdecomp (j : J) : x j + down j = mu + up j := by
    by_cases hj : x j ≤ mu
    · simp [up,down,max_eq_left (sub_nonneg.mpr hj),max_eq_right (sub_nonpos.mpr hj)] <;> ring
    · have hmr : mu ≤ x j := le_of_not_ge hj
      simp [up,down,max_eq_left (sub_nonneg.mpr hmr),max_eq_right (sub_nonpos.mpr hmr)] <;> ring
  have heq : ∑ j, w j*down j = ∑ j, w j*up j := by
    have h : ∑ j, w j*(x j+down j) = ∑ j, w j*(mu+up j) :=
      Finset.sum_congr rfl (fun j _ => congrArg (w j * ·) (hdecomp j))
    simp_rw [mul_add,Finset.sum_add_distrib,hmean,← Finset.sum_mul,hnorm,one_mul] at h
    linarith
  have hup : ∑ j, w j*up j ≤ lam := by
    calc
      _ ≤ ∑ j, w j*lam := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (max_le (by linarith [hcap j]) hlam) (hw j))
      _ = _ := by rw [← Finset.sum_mul,hnorm,one_mul]
  let S : Finset J := Finset.univ.filter (fun j => x j < mu-xi/2)
  have hsmall : (∑ j ∈ S, w j)*(xi/2) ≤ ∑ j, w j*down j := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ j ∈ S, w j*down j := by
        refine Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j))
        have ht := (Finset.mem_filter.mp hj).2
        exact (by linarith : xi/2 ≤ mu - x j).trans (le_max_left _ _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => mul_nonneg (hw j) (le_max_right _ _))
  rw [heq] at hsmall
  have hmass := hsmall.trans hup
  change ∑ j ∈ S, w j ≤ 2*lam/xi
  apply (le_div_iff₀ hxi).mpr
  linarith only [hmass]

/-- A move bounded by mean plus λ cannot gain more than στ on a normal
atom, throughout τ≥τ₀, when ξ=στ₀ and λ≤ξ/2. This is the direct input of
the stable-comparison lemma; no assumptions about graph components. -/
theorem no_normal_move_gain_above_threshold
    {x y mu lam xi sig tau0 tau : ℝ}
    (hnormal : mu-xi/2 ≤ x) (hcap : y ≤ mu+lam)
    (hlam : lam ≤ xi/2) (hxi : xi = sig*tau0) (hsig : 0 ≤ sig) (htau : tau0 ≤ tau) :
    y-x ≤ sig*tau := by
  have hh := mul_le_mul_of_nonneg_left htau hsig
  linarith only [hnormal,hcap,hlam,hxi,hh]

#print axioms exceptional_mass_of_price_cap
#print axioms no_normal_move_gain_above_threshold
end LeanSuite.SamplingProgress
