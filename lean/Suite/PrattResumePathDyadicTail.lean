import Suite.PrattResumeQuarticScale

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

/-- Total actual weighted path mass over a set of admissible first
    indices and all admissible subsequent choices. The paths may share
    labels; each choice of multipliers is summed separately. -/
def prattIndexedPathMass
    (B : ℕ→Finset ℕ) (G : ℕ→Prop) [DecidablePred G] (W : ℕ→ℝ)
    (A S : Finset ℕ) (n q : ℕ) : ℝ :=
  ∑ i∈A,prattIndexSum S n (fun is=>prattPathMass B G W (i::is) q)

/-- Geometric scale cutoff and first-scale advantage with exact constants.
    This statement covers both tiny-run mass and large-first/small-tail
    mass, before the source's choice of cutoff threshold. -/
theorem pratt_path_dyadic_tail
    (B : ℕ→Finset ℕ) (G : ℕ→Prop) [DecidablePred G]
    (W : ℕ→ℝ) (hW : ∀ m,0≤W m) (C : ℝ) (hC : 0≤C)
    (hOne : ∀ i n, G n → (∑ m∈(B i).filter (fun m=>G (m*n+1)),W m)≤C)
    (hTwo : ∀ i j n, G n →
      (∑ m∈(B i).filter (fun m=>G (m*n+1)),
        W m*(∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)) ≤ C^2*((1:ℝ)/2)^(i-j))
    (A S : Finset ℕ) (L N n q : ℕ)
    (hFirst : ∀ i ∈ A,L ≤ i)
    (hTail : ∀ j ∈ S,j≤N)
    (hZero : n=0 → ∀ i ∈ A,i≤N)
    (hq : G q) :
    prattIndexedPathMass B G W A S n q ≤
      (C*(2/(1-prattDescentBase)))^(n+1)*(prattScale N/prattScale L)^(1/4:ℝ) := by
  classical
  let r := prattDescentBase
  let D := 2/(1-r)
  have hrp : 0<r := prattDescentBase_pos
  have hr1 : r<1 := prattDescentBase_lt_one
  have hDp : 0<D := by unfold D; exact div_pos (by norm_num) (sub_pos.mpr hr1)
  have hRat (i : ℕ) : 0≤r^i/r^N := by positivity
  have Hpoint (i : ℕ) (hi : i ∈ A) :
      prattIndexSum S n (fun is=>prattPathMass B G W (i::is) q) ≤
        C^(n+1)*(r^i/r^N)*D^n := by
    cases n with
    | zero =>
        simp only [prattIndexSum,pow_one,pow_zero,mul_one]
        have HN : i≤N := hZero rfl i hi
        have Hr := pow_le_pow_of_le_one hrp.le hr1.le HN
        have Hratio : 1≤r^i/r^N := (le_div_iff₀ (pow_pos hrp _)).mpr (by
          simpa only [one_mul] using Hr)
        have H := hOne i q hq
        refine (by simpa only [prattPathMass,pow_zero,mul_one] using H :
          prattPathMass B G W [i] q≤C).trans ?_
        have HC := mul_le_mul_of_nonneg_left Hratio hC
        simpa only [mul_one,Nat.zero_add,pow_one] using HC
    | succ n =>
        exact pratt_path_index_sum_bound B G W hW C hC hOne hTwo i n N q S hTail hq
  have HB : (∑ i∈A,r^i)≤r^L/(1-r) := pratt_geometric_starting_budget A L hFirst
  have Hcoef : 0≤C^(n+1)*D^n/r^N := by positivity
  unfold prattIndexedPathMass
  calc
    _ ≤ ∑ i∈A,C^(n+1)*(r^i/r^N)*D^n := Finset.sum_le_sum Hpoint
    _ = (C^(n+1)*D^n/r^N)*(∑ i∈A,r^i) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _=>by ring)
    _ ≤ (C^(n+1)*D^n/r^N)*(r^L/(1-r)) := mul_le_mul_of_nonneg_left HB Hcoef
    _ = (C^(n+1)*D^n)*(1/(1-r))*(r^L/r^N) := by ring
    _ ≤ (C^(n+1)*D^n)*D*(r^L/r^N) := by
      apply mul_le_mul_of_nonneg_right _ (hRat L)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold D
      exact div_le_div_of_nonneg_right (by norm_num) (sub_nonneg.mpr hr1.le)
    _ = _ := by
      change C^(n+1)*D^n*D*(r^L/r^N) =
        (C*D)^(n+1)*(prattScale N/prattScale L)^(1/4:ℝ)
      rw [show C^(n+1)*D^n*D=(C*D)^(n+1) by rw [mul_pow,pow_succ D]; ring]
      rw [show r^L/r^N=(prattScale N/prattScale L)^(1/4:ℝ) from pratt_endpoint_tilt_exact L N]

#print axioms pratt_path_dyadic_tail
end
end Pratt
