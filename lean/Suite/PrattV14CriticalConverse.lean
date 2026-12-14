import Suite.PrattV14InfiniteBlocks
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Pratt
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 650000

/-- Low-prime reciprocal tail controlled by an actual exponential
    weighted moment on the same finite set; this is the direct rigorous
    converse in the manuscript, preceding the asymptotic liminf step. -/
theorem low_tail_from_exponential_moment (S : Finset ℕ) (H : ℕ→ℕ)
    (h : ℕ) (t σ L : ℝ) (ht : 0≤t) (hσ : 0≤σ) (hL : 0<L)
    (hP : ∀ p∈S,1<p) (hH : ∀ p∈S,h≤H p) (hCut : ∀ p∈S,(p:ℝ)≤Real.exp L) :
    (∑ p∈S,1/(p:ℝ)) ≤ L^σ*Real.exp (-t*(h:ℝ)) *
      (∑ p∈S, Real.exp (t*(H p:ℝ))/((p:ℝ)*(Real.log p)^σ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have h₁ : (1:ℝ)<p := by exact_mod_cast hP p hp
  have hp' : (0:ℝ)<p := zero_lt_one.trans h₁
  have hlog : 0<Real.log p := Real.log_pos h₁
  have hpow : 0<(Real.log p)^σ := Real.rpow_pos_of_pos hlog _
  have hlim : Real.log p≤L := by
    simpa using Real.log_le_log hp' (hCut p hp)
  have hpowL := Real.rpow_le_rpow hlog.le hlim hσ
  have hExp : 1≤ Real.exp (-t*(h:ℝ))*Real.exp (t*(H p:ℝ)) := by
    rw [← Real.exp_add,← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have HH : (h:ℝ)≤H p := by exact_mod_cast hH p hp
    nlinarith only [mul_le_mul_of_nonneg_left HH ht]
  have Hdiv : (Real.log p)^σ ≤ L^σ*(Real.exp (-t*(h:ℝ))*Real.exp (t*(H p:ℝ))) :=
    hpowL.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hExp (Real.rpow_nonneg hL.le _))
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos hp' hpow)).mpr
  convert Hdiv using 1 <;> field_simp [hp'.ne'] <;> ring

/-- If the full nonnegative moment exists, the finite low-label tail is
    bounded using that moment, with no truncation equality assumed. -/
theorem low_tail_from_summable_moment (S : Finset ℕ) (H : ℕ→ℕ)
    (w : ℕ→ℝ) (h : ℕ) (t σ L : ℝ) (ht : 0≤t) (hσ : 0≤σ) (hL : 0<L)
    (hP : ∀ p∈S,1<p) (hH : ∀ p∈S,h≤H p) (hCut : ∀ p∈S,(p:ℝ)≤Real.exp L)
    (hw : ∀ p,0≤w p) (hExact : ∀ p∈S,w p=Real.exp (t*(H p:ℝ))/((p:ℝ)*(Real.log p)^σ))
    (hsum : Summable w) :
    (∑ p∈S,1/(p:ℝ)) ≤ L^σ*Real.exp (-t*(h:ℝ))*(∑' p,w p) := by
  apply (low_tail_from_exponential_moment S H h t σ L ht hσ hL hP hH hCut).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have HE :
    (∑ p∈S, Real.exp (t*(H p:ℝ))/((p:ℝ)*(Real.log p)^σ)) = ∑ p∈S,w p :=
    Finset.sum_congr rfl (fun p hp => (hExact p hp).symm)
  rw [HE]
  exact hsum.sum_le_tsum S (fun p _ => hw p)

#print axioms low_tail_from_exponential_moment
#print axioms low_tail_from_summable_moment
end
end Pratt
