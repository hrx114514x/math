import Suite.PrattResumePointwiseSuccessors
import Suite.PrattResumeLargeLinkRate
import Suite.PrattResumeWeightedGridBudget

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000

def prattWeightedDyad (σ q M : ℕ) : ℝ :=
    ∑ m ∈ (Finset.Ioc M (2*M)).filter (fun m=>(m*q+1).Prime),
      prattLogWeight σ (m*q+1)/prattLogWeight σ q

/-- Completed large-link weight summation over arbitrary finite families
    of actual dyads, conditional only on the verified medium AP rates
    holding off their exceptional set. The high links are handled by
    the independent pointwise one-dimensional sieve. -/
theorem pratt_large_link_grid_row (S : Finset ℕ) (q σ : ℕ) (L x η C : ℝ)
    (hq : q.Prime) (hqL : Real.log (q:ℝ)≤2*L)
    (hL : 0<L) (hU : 1≤Real.log L)
    (hxU : 2*Real.log L≤x) (hx : 4*Real.log 2≤x)
    (hη : 0≤η) (hC : 250000*Real.exp 2≤C) (hσ : 0<σ)
    (hS : ∀ i∈S,x≤((i+1:ℕ):ℝ)*Real.log 2)
    (hAP : ∀ i∈S, 
      let M : ℕ := 2^(i+1)
      let v := Real.log (M:ℝ)
      v≤2*L →
        (dyadicPrimeSuccessorCount M q:ℝ)≤C*(M:ℝ)*
          ((1+(η*L/Real.log L)/v)/L+1/(v*(1+Real.log (v/Real.log L))^2))) :
    (∑ i∈S,prattWeightedDyad σ q (2^(i+1))) ≤
      C*(4/((σ:ℝ)*Real.log 2)+5*η/Real.log 2+
        largeLinkLogPotential (Real.log L) (x/2)/Real.log 2) := by
  classical
  let a := Real.log 2
  let u := Real.log (q:ℝ)
  let U := Real.log L
  have ha : (1/2:ℝ)≤a := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at H
    change (1/2:ℝ)≤Real.log 2
    linarith
  have ha0 : 0<a := by linarith
  have hu : 0<u := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hUp : 0<U := by linarith
  have hC0 : 0≤C := (by positivity : 0≤250000*Real.exp 2).trans hC
  apply pratt_weighted_grid_budget S (fun i=>prattWeightedDyad σ q (2^(i+1)))
    a u L x η C σ ha hu hL hU hxU hx hη hC0 hσ hS
  intro i hi
  let M : ℕ := 2^(i+1)
  let v := ((i+1:ℕ):ℝ)*a
  let t := (u/(u+v))^σ
  let H := η*L/U
  let w := 1+Real.log (v/U)
  let p := u^σ/(u+v)^(σ+1)
  let r := C*((1+H/v)/L+1/(v*w^2))
  have hM2 : 2≤M := by
    unfold M
    simpa only [pow_one] using
      (pow_le_pow_right' (by decide : 1≤(2:ℕ)) (by omega : 1 ≤ i+1))
  have hMP : (0:ℝ)<M := by exact_mod_cast (by omega : 0<M)
  have hV : Real.log (M:ℝ)=v := by unfold M v a; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hv : 0<v := by unfold v; positivity
  have ht : 0≤t := by unfold t; positivity
  have hVU : U≤v := (by linarith : U≤x).trans (hS i hi)
  have hRw : prattWeightedDyad σ q M ≤ (dyadicPrimeSuccessorCount M q:ℝ)*(1/(M:ℝ))*t := by
    have H := pratt_dyadic_weight_sum σ q M hq.one_lt (by omega)
    rw [hV] at H
    exact H
  have hRate (A : ℝ) (hA : (dyadicPrimeSuccessorCount M q:ℝ)≤(M:ℝ)*A) :
      prattWeightedDyad σ q M≤A*t := by
    refine hRw.trans ?_
    have HM := mul_le_mul_of_nonneg_right hA (show 0≤1/(M:ℝ) by positivity)
    have HM' : (dyadicPrimeSuccessorCount M q:ℝ)*(1/(M:ℝ))≤A :=
      HM.trans_eq (by field_simp [hMP.ne'])
    exact mul_le_mul_of_nonneg_right HM' ht
  change prattWeightedDyad σ q M≤C*(4*p+
    if v≤2*L then η/(U*v)+1/(v*w^2) else 0)
  by_cases Hmid : v≤2*L
  · rw [if_pos Hmid]
    have hAH := hAP i hi
    dsimp only at hAH
    change Real.log (M:ℝ)≤2*L → (dyadicPrimeSuccessorCount M q:ℝ)≤C*(M:ℝ)*
        ((1+(η*L/U)/Real.log (M:ℝ))/L+
          1/(Real.log (M:ℝ)*(1+Real.log (Real.log (M:ℝ)/U))^2)) at hAH
    rw [hV] at hAH
    have HR := hRate r ((hAH Hmid).trans_eq (by unfold r H w; ring))
    have HmidRate := pratt_large_link_middle_rate u v L U H σ hu hv hL (by unfold H; positivity)
      hUp hVU hqL Hmid
    calc
      _ ≤ r*t := HR
      _ ≤ _ := by
        have HT :
            H/(v*L)=η/(U*v) := by unfold H; field_simp [hL.ne',hUp.ne',hv.ne']; ring
        rw [← HT]
        unfold r
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC0
        simpa only [p,t,w,add_assoc] using HmidRate
  · rw [if_neg Hmid,add_zero]
    have Hhigh := pratt_pointwise_successor_dyad M q hM2 hq
    rw [hV] at Hhigh
    have HC := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hMP.le) (show 0≤1/v by positivity)
    have Hpoint : (dyadicPrimeSuccessorCount M q:ℝ)≤(M:ℝ)*(C/v) := by
      exact Hhigh.trans (((show (250000*Real.exp 2)*(M:ℝ)/v =
        (250000*Real.exp 2)*(M:ℝ)*(1/v) by ring).le.trans HC).trans_eq (by ring))
    have Hgt : u≤v := hqL.trans (le_of_not_ge Hmid)
    have H := hRate (C/v) Hpoint
    have H' := pratt_large_link_high_rate u v σ hu hv Hgt
    calc
      _ ≤ (C/v)*t := H
      _ = C*((1/v)*t) := by ring
      _ ≤ C*(2*p) := mul_le_mul_of_nonneg_left H' hC0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC0
        exact mul_le_mul_of_nonneg_right (by norm_num) (by unfold p; positivity)

#print axioms pratt_large_link_grid_row
end
end Pratt
