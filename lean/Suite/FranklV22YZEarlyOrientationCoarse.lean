import Suite.FranklV22YZEarlyOrientationVariational
import Mathlib.Tactic

namespace FranklV22YZEarlyOrientationCoarse
open Real Set FranklV22YZEarlyOrientationVariational
open FranklV22YZEarlyCountCurvature (KL)
open scoped BigOperators

noncomputable def polyConstant (τ ρ d b : ℝ) := polyC τ ρ d b 0

theorem poly_coeff_expansion {τ ρ d b x : ℝ} (hτ : τ∈Ioo (0:ℝ) 1) :
    polyC τ ρ d b x=quadraticCoef τ d b*x^2+linearCoef τ ρ d b*x+polyConstant τ ρ d b := by
  unfold polyConstant polyC hermiteQuad
  rw [part_bregman_exact hτ]
  unfold linearCoef quadraticCoef logOddsShift ell
  ring

noncomputable def orientationPolyPay (τ ρ d b p s : ℝ) :=
  s*logOddsShift τ ρ d 0-d*p*s-
    rollingCost (quadraticCoef τ d b) (linearCoef τ ρ d b) (polyConstant τ ρ d b) p

theorem original_coarse_poly_paid (τ ρ d b p t : ℝ)
    (hτ : τ∈Ioc (0:ℝ) (1/2)) (hd : 0≤d)
    (hb : b∈Ioc (0:ℝ) 1) (hp : p∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    orientationPolyPay τ ρ d b p ((1-p)*(t-ρ)) ≤ (1-p)*KL t ρ := by
  have H := original_fitted_tilt_polynomial_lower τ ρ d b p t hτ hd hb hp ht
  rw [poly_coeff_expansion ⟨hτ.1,by linarith [hτ.2]⟩] at H
  unfold orientationPolyPay rollingCost logOddsShift
  unfold logOddsShift at H
  linear_combination H

/-- The exact two-coordinate covariance displacement before conditional averaging.
The two displayed first-order terms vanish using the measured conditional means. -/
theorem orientation_conditional_displacement
    (τ ρ d b m p ph s sh : ℝ)
    (hτ : τ∈Ioo (0:ℝ) 1) (hb : 0<b) (hm : 0<m)
    (hp : p≤1) (hph : ph≤1) :
    let Q := quadraticCoef τ d b
    let J := linearCoef τ ρ d b
    let C := polyConstant τ ρ d b
    let Z := s+(ρ/m)*p
    let Zh := sh+(ρ/m)*ph
    (d*ph-logOddsShift τ ρ d 0)*(s-sh)+(d*sh+rollingSlope Q J C ph)*(p-ph)
      -(2*Q+J+d*ρ/m)*(p-ph)^2+d*(p-ph)*(Z-Zh)
        ≤ orientationPolyPay τ ρ d b ph sh-orientationPolyPay τ ρ d b p s := by
  dsimp only
  have Q0 : 0≤quadraticCoef τ d b := by
    have T := tilted_interior (d:=d) (x:=b) hτ
    exact div_nonneg (KL_nonneg_exact hτ ⟨T.1.le,T.2.le⟩) (sq_nonneg _)
  have H := rolling_curvature_exact (quadraticCoef τ d b) (linearCoef τ ρ d b)
    (polyConstant τ ρ d b) p ph Q0 hp hph
  unfold orientationPolyPay
  linear_combination H


theorem actual_one_cell_orientation_pullback {ι : Type*} [Fintype ι]
    (τ ρ d b m ph sh : ℝ) (w p s : ι→ℝ)
    (hτ : τ∈Ioo (0:ℝ) 1) (hb : 0<b) (hm : 0<m)
    (hp : ∀ i,p i≤1) (hph : ph≤1) (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (meanP : ∑ i,w i*p i=ph) (meanS : ∑ i,w i*s i=sh) :
    let Q := quadraticCoef τ d b
    let J := linearCoef τ ρ d b
    let Z (i : ι) := s i+(ρ/m)*p i
    let Zh := sh+(ρ/m)*ph;
    -(2*Q+J+d*ρ/m)*(∑ i,w i*(p i-ph)^2)
      +d*(∑ i,w i*(p i-ph)*(Z i-Zh))
        ≤ orientationPolyPay τ ρ d b ph sh - (∑ i,w i*orientationPolyPay τ ρ d b (p i) (s i)) := by
  dsimp only
  let Q := quadraticCoef τ d b
  let J := linearCoef τ ρ d b
  let C := polyConstant τ ρ d b
  let Z (i : ι) := s i+(ρ/m)*p i
  let Zh := sh+(ρ/m)*ph
  let X := d*ph-logOddsShift τ ρ d 0
  let Y := d*sh+rollingSlope Q J C ph
  let bound := 2*Q+J+d*ρ/m
  have P (i : ι) :
      X*(w i*(s i-sh))+Y*(w i*(p i-ph))-bound*(w i*(p i-ph)^2)+
        d*(w i*(p i-ph)*(Z i-Zh)) ≤
      orientationPolyPay τ ρ d b ph sh*w i-w i*orientationPolyPay τ ρ d b (p i) (s i) := by
    have A := mul_le_mul_of_nonneg_left (orientation_conditional_displacement τ ρ d b m
      (p i) ph (s i) sh hτ hb hm (hp i) hph) (hw i)
    dsimp only [X,Y,Z,Zh,Q,J,C,bound]
    linear_combination A
  have D := Finset.sum_le_sum (s:=Finset.univ) fun i _=>P i
  have E1 : (∑ i,w i*(s i-sh))=0 := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,meanS,hw1,one_mul,sub_self]
  have E2 : (∑ i,w i*(p i-ph))=0 := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,meanP,hw1,one_mul,sub_self]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,E1,E2,hw1,mul_one,
    mul_zero,zero_add,zero_sub] at D
  simpa only [neg_mul,bound,Q,J,Z,Zh] using D

theorem exact_orientation_coarse_variance_payment {ι J : Type*} [Fintype ι] [Fintype J]
    (τ ρ d b m A M g : ℝ) (v : J→ℝ) (w p s : J→ι→ℝ)
    (ph th : J→ℝ)
    (hτ : τ∈Ioc (0:ℝ) (1/2)) (hb : b∈Ioc (0:ℝ) 1)
    (hd : 0≤d) (hm : 0<m) (hA : 0≤A) (hM : 0≤M)
    (hv : ∀ j,0≤v j) (hw : ∀ j i,0≤w j i) (hw1 : ∀ j,∑ i,w j i=1)
    (hp : ∀ j i,p j i≤1) (hph : ∀ j,ph j∈Icc 0 1) (hth : ∀ j,th j∈Icc 0 1)
    (meanP : ∀ j,∑ i,w j i*p j i=ph j)
    (meanS : ∀ j,∑ i,w j i*s j i=(1-ph j)*(th j-ρ))
    (gpay : 2*(∑ j,v j*∑ i,w j i*(p j i-ph j)^2)≤g)
    (prem : 0<M-A*(2*quadraticCoef τ d b+linearCoef τ ρ d b+d*ρ/m)/2) :
    let sh (j : J) := (1-ph j)*(th j-ρ)
    let rem := M-A*(2*quadraticCoef τ d b+linearCoef τ ρ d b+d*ρ/m)/2
    let zd (j : J) (i : ι) := s j i+(ρ/m)*p j i-(sh j+(ρ/m)*ph j)
    A*(∑ j,v j*∑ i,w j i*orientationPolyPay τ ρ d b (p j i) (s j i))-
      ((A*d)^2/(8*rem))*(∑ j,v j*∑ i,w j i*(zd j i)^2)
        ≤ A*(∑ j,v j*((1-ph j)*KL (th j) ρ))+M*g := by
  dsimp only
  let sh (j : J) := (1-ph j)*(th j-ρ)
  let zd (j : J) (i : ι) := s j i+(ρ/m)*p j i-(sh j+(ρ/m)*ph j)
  let R := 2*quadraticCoef τ d b+linearCoef τ ρ d b+d*ρ/m
  let rem := M-A*R/2
  have τI : τ∈Ioo (0:ℝ) 1 := ⟨hτ.1,by linarith [hτ.2]⟩
  have C (j : J) := actual_one_cell_orientation_pullback τ ρ d b m (ph j) (sh j)
    (w j) (p j) (s j) τI hb.1 hm (hp j) (hph j).2 (hw j) (hw1 j) (meanP j) (meanS j)
  have G (j : J) := original_coarse_poly_paid τ ρ d b (ph j) (th j) hτ hd hb (hph j) (hth j)
  have CG (j : J) :
      -R*(∑ i,w j i*(p j i-ph j)^2)+d*(∑ i,w j i*(p j i-ph j)*zd j i) ≤
      (1-ph j)*KL (th j) ρ-∑ i,w j i*orientationPolyPay τ ρ d b (p j i) (s j i) :=
    (C j).trans (sub_le_sub_right (G j) _)
  have S := Finset.sum_le_sum (s:=Finset.univ) fun j _=>mul_le_mul_of_nonneg_left (CG j) (hv j)
  have L (j : J) :
      v j*(-R*(∑ i,w j i*(p j i-ph j)^2)+d*(∑ i,w j i*(p j i-ph j)*zd j i)) =
      -R*(v j*(∑ i,w j i*(p j i-ph j)^2))+d*(v j*(∑ i,w j i*(p j i-ph j)*zd j i)) := by ring
  have RR (j : J) : v j*((1-ph j)*KL (th j) ρ-∑ i,w j i*orientationPolyPay τ ρ d b (p j i) (s j i)) =
      v j*((1-ph j)*KL (th j) ρ)-v j*(∑ i,w j i*orientationPolyPay τ ρ d b (p j i) (s j i)) := by ring
  simp_rw [L,RR] at S
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc] at S
  have P := mul_le_mul_of_nonneg_left S hA
  have T := mul_le_mul_of_nonneg_left gpay hM
  let Pδ : J×ι→ℝ := fun j=>p j.1 j.2-ph j.1
  let Zδ : J×ι→ℝ := fun j=>zd j.1 j.2
  let W : J×ι→ℝ := fun j=>v j.1*w j.1 j.2
  have H := actual_orientation_variance_charge rem (A*d) Pδ Zδ W prem
    (fun j=>mul_nonneg (hv j.1) (hw j.1 j.2))
  simp only [Fintype.sum_prod_type,Pδ,Zδ,W,mul_assoc,← Finset.mul_sum] at H
  dsimp only [rem,R,zd,sh] at H P ⊢
  linear_combination P + T + H


theorem actual_cell_pinsker_with_endpoints {ι : Type*} [Fintype ι] (p w : ι→ℝ) (m : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hp : ∀ i,p i∈Icc 0 1) (hm : ∑ i,w i*p i=m)
    (hM : m∈Icc (0:ℝ) 1) :
    2*(∑ i,w i*(p i-m)^2) ≤ ∑ i,w i*KL (p i) m := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases H : w i=0
  · simp [H]
  have wp : 0<w i := lt_of_le_of_ne (hw i) (Ne.symm H)
  have E (u : ℝ) : 2*(u-u)^2=KL u u := by
    simp [KL]
  by_cases L : m=0
  · have Z : w i*p i=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (hw j) (hp j).1)).1
        (hm.trans L) i hi
    have D := (mul_eq_zero.mp Z).resolve_left H
    rw [D,L,show KL 0 0=0 by simp [KL]]
    norm_num
  by_cases R : m=1
  · have B : (∑ j,w j*(1-p j))=0 := by
      simp_rw [mul_sub,Finset.sum_sub_distrib,mul_one,hW,hm,R,sub_self]
    have Z : w i*(1-p i)=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (hw j) (sub_nonneg.mpr (hp j).2))).1
        B i hi
    have D : p i=1 := (sub_eq_zero.mp ((mul_eq_zero.mp Z).resolve_left H)).symm
    rw [D,R,show KL 1 1=0 by simp [KL]]
    norm_num
  have P := FranklV22ThreeCopyBinaryPinsker.binary_pinsker
      (lt_of_le_of_ne hM.1 (Ne.symm L)) (lt_of_le_of_ne hM.2 R) (hp i).1 (hp i).2
  rw [← kl_matches_Bernoulli] at P
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left P (hw i)

theorem conditional_center_variance {ι : Type*} [Fintype ι] (w z : ι→ℝ) (m c : ℝ)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*z i=m) :
    (∑ i,w i*(z i-m)^2)≤∑ i,w i*(z i-c)^2 := by
  have R (i : ι) : w i*(z i-c)^2=w i*(z i-m)^2+
      2*(m-c)*(w i*z i)+(c^2-m^2)*w i := by ring
  simp_rw [R,Finset.sum_add_distrib,← Finset.mul_sum,hw1,mul_one,hm]
  nlinarith [sq_nonneg (m-c)]

theorem variance_adjusted_orientation_actual_pair (m ρ x y : ℝ)
    (hm : 0<m) (hρ : ρ=(1-m)/(1+m)) :
    ((1-x)*(1-y)-ρ*(1-x*y))+(ρ/m)*(x*y)-(1-ρ-m)=(x-m)*(y-m)/m := by
  rw [hρ]
  have H : 1+m≠0 := by linarith
  field_simp [H,hm.ne',mul_ne_zero H hm.ne']
  <;> ring

end FranklV22YZEarlyOrientationCoarse
#print axioms FranklV22YZEarlyOrientationCoarse.actual_cell_pinsker_with_endpoints
#print axioms FranklV22YZEarlyOrientationCoarse.exact_orientation_coarse_variance_payment
