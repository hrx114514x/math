import Suite.FranklV22YZEarlyOrientationCoarse
import Suite.FranklV22YZEarlyOrientationMomentPayment
namespace FranklV22YZEarlyOrientationPairMoments
open Real Set
open scoped BigOperators
open FranklV22YZEarlyOrientationVariational
open FranklV22YZEarlyOrientationCoarse
open FranklV22YZEarlyOrientationMomentPayment
open FranklV22YZEarlyCountCurvature (KL)

noncomputable def pairMean {I : Type*} [Fintype I] (w : I→ℝ) (F : I→I→ℝ) :=
  ∑ k,w k*(∑ i,w i*F i k)

theorem pair_mul {I : Type*} [Fintype I] (w f g : I→ℝ) :
    pairMean w (fun i k=>f i*g k)=(∑ i,w i*f i)*(∑ k,w k*g k) := by
  unfold pairMean
  have E (k : I) : (∑ i,w i*(f i*g k))=(∑ i,w i*f i)*g k := by
    simp_rw [← mul_assoc,← Finset.sum_mul]
  simp_rw [E]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem pair_add {I : Type*} [Fintype I] (w : I→ℝ) (f g : I→I→ℝ) :
    pairMean w (fun i k=>f i k+g i k)=pairMean w f+pairMean w g := by
  simp [pairMean,mul_add,Finset.sum_add_distrib]

theorem pair_sub {I : Type*} [Fintype I] (w : I→ℝ) (f g : I→I→ℝ) :
    pairMean w (fun i k=>f i k-g i k)=pairMean w f-pairMean w g := by
  simp [pairMean,mul_sub,Finset.sum_sub_distrib]

theorem pair_scale {I : Type*} [Fintype I] (w : I→ℝ) (f : I→I→ℝ) (c : ℝ) :
    pairMean w (fun i k=>c*f i k)=c*pairMean w f := by
  unfold pairMean
  simp_rw [mul_left_comm,← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem pair_constant {I : Type*} [Fintype I] (w : I→ℝ) (c : ℝ) (hw : ∑ i,w i=1) :
    pairMean w (fun _ _=>c)=c := by
  simpa [hw,←Finset.sum_mul] using pair_mul w (fun _=>c) (fun _=>1)

theorem pair_p_n {I : Type*} [Fintype I] (w x : I→ℝ) (n : ℕ) :
    pairMean w (fun i k=>(x i*x k)^n)=(∑ i,w i*(x i)^n)^2 := by
  simp only [mul_pow,pair_mul,pow_two]

noncomputable def orientS (ρ x y : ℝ) := (1-x)*(1-y)-ρ*(1-x*y)

theorem exact_s_mean {I : Type*} [Fintype I] (w x : I→ℝ) (m ρ : ℝ)
    (hw : ∑ i,w i=1) (hm : ∑ i,w i*x i=m) (hm0 : 0<m)
    (hρ : ρ=(1-m)/(1+m)) : pairMean w (fun i k=>orientS ρ (x i) (x k))=0 := by
  unfold orientS
  rw [pair_sub,pair_mul,pair_scale,pair_sub,pair_constant w 1 hw,pair_mul,hm]
  have X : (∑ i,w i*(1-x i))=1-m := by
    simp [mul_sub,Finset.sum_sub_distrib,hw,hm]
  rw [X,hρ]
  have H : 1+m≠0 := by linarith
  field_simp [H]
  <;> ring

theorem exact_ps_mean {I : Type*} [Fintype I] (w x : I→ℝ) (m ρ : ℝ) (hm : ∑ i,w i*x i=m) :
    let u2 := ∑ i,w i*(x i)^2
    pairMean w (fun i k=>(x i*x k)*orientS ρ (x i) (x k)) =
      (1-ρ)*m^2-2*m*u2+(1+ρ)*u2^2 := by
  dsimp only
  have E :
      (fun i k=>(x i*x k)*orientS ρ (x i) (x k))=
      (fun i k=>(1-ρ)*(x i*x k)-(x i)^2*x k-x i*(x k)^2+(1+ρ)*((x i)^2*(x k)^2)) := by
    funext i k
    unfold orientS
    ring
  rw [E,pair_add,pair_sub,pair_sub,pair_scale,pair_mul,pair_mul,pair_mul,pair_scale,pair_mul,
    hm]
  ring

noncomputable def fixedMomentPart (m A Q J C : ℝ) := -A*((J-C)*m^2+C)

theorem actual_orientation_polynomial_is_moments {I : Type*} [Fintype I]
    (w x : I→ℝ) (m ρ τ d b A c4 : ℝ)
    (hw : ∑ i,w i=1) (hm : ∑ i,w i*x i=m) (hm0 : 0<m)
    (hρ : ρ=(1-m)/(1+m)) :
    let Q := quadraticCoef τ d b
    let J := linearCoef τ ρ d b
    let C := polyConstant τ ρ d b
    let u2 := ∑ i,w i*(x i)^2
    let u3 := ∑ i,w i*(x i)^3
    A*pairMean w (fun i k=>orientationPolyPay τ ρ d b (x i*x k) (orientS ρ (x i) (x k)))-
      c4*((u2-m^2)^2/m^2)
      = fixedMomentPart m A Q J C+orientMoment m ρ (A*d) (A*(Q-J)) (A*Q) c4 u2 u3 := by
  dsimp only
  let Q := quadraticCoef τ d b
  let J := linearCoef τ ρ d b
  let C := polyConstant τ ρ d b
  let p (i k : I) := x i*x k
  let s (i k : I) := orientS ρ (x i) (x k)
  let ℓ := logOddsShift τ ρ d 0
  have E :
      (fun i k=>orientationPolyPay τ ρ d b (p i k) (s i k))=
      (fun i k=>ℓ*s i k-d*(p i k*s i k)+Q*(p i k)^3-
        (Q-J)*(p i k)^2-(J-C)*p i k-C) := by
    funext i k
    unfold orientationPolyPay rollingCost
    dsimp only [ℓ,Q,J,C]
    ring
  change A*pairMean w (fun i k=>orientationPolyPay τ ρ d b (p i k) (s i k))-
    c4*(((∑ i,w i*(x i)^2)-m^2)^2/m^2)=_
  rw [E,pair_sub,pair_sub,pair_sub,pair_add,pair_sub,pair_scale,pair_scale,pair_scale,pair_scale,pair_scale,
    pair_constant w C hw]
  dsimp only [p,s]
  rw [exact_s_mean w x m ρ hw hm hm0 hρ,exact_ps_mean w x m ρ hm,
    pair_p_n w x 3,pair_p_n w x 2,pair_mul,hm]
  unfold orientMoment fixedMomentPart
  dsimp only [Q,J,C]
  ring


theorem hermite_anchor_eq {τ d b x : ℝ} (hb : b≠0) (hx : x=0∨x=b) :
    hermiteQuad (part τ d) (fun z=> -d*tilted τ d z) b x=part τ d x := by
  rcases hx with rfl|rfl
  · unfold hermiteQuad
    field_simp [hb]
    ring
  · simp [hermiteQuad]

theorem orientationPay_at_anchor {τ ρ d b x : ℝ} (hτ : τ∈Ioo (0:ℝ) 1)
    (hb : b≠0) (hx : x=0∨x=b) :
    orientationPolyPay τ ρ d b x ((1-x)*(tilted τ d x-ρ))=
      (1-x)*KL (tilted τ d x) ρ := by
  have H := exact_legendre_parameter τ ρ d x (tilted τ d x) hτ
  have K : KL (tilted τ d x) (tilted τ d x)=0 := by simp [KL]
  rw [K,sub_zero] at H
  have P := poly_coeff_expansion (ρ:=ρ) (d:=d) (b:=b) (x:=x) hτ
  unfold polyC at P
  rw [hermite_anchor_eq hb hx] at P
  have T := congrArg (fun z : ℝ => (1-x)*z) P
  have C := congrArg (fun z : ℝ => (1-x)*z) H
  unfold orientationPolyPay rollingCost logOddsShift
  unfold logOddsShift at T C
  linear_combination T-C

noncomputable def orientationFitPay (q m ρ : ℝ) :=
  (1-(m/q)^2)*KL (actualT0 q m) ρ+
    (m/q)^2*(1-q*q)*KL (actualT1 q) ρ

theorem exact_original_fitted_orientation_law (q m ρ : ℝ) (hm : 0.6112≤m) (hmq : m≤q) (hq : q<1) :
    let w (b : Bool) := if b then m/q else 1-m/q
    let x (b : Bool) := if b then q else 0
    pairMean w (fun i k=>orientationPolyPay (actualT0 q m) ρ (actualD q m) (q*q)
      (x i*x k) (orientS ρ (x i) (x k)))=orientationFitPay q m ρ := by
  dsimp only
  let τ := actualT0 q m
  let d := actualD q m
  let b := q*q
  let r := m/q
  have m0 : 0<m := by linarith
  have q0 : 0<q := m0.trans_le hmq
  have r0 : 0≤r := div_nonneg m0.le q0.le
  have r1 : 0<1+r := by linarith
  have b0 : b≠0 := mul_ne_zero q0.ne' q0.ne'
  have τI : τ∈Ioo (0:ℝ) 1 := ⟨(actualT0_range q m hm hmq hq).1,by linarith [(actualT0_range q m hm hmq hq).2]⟩
  have T0 : tilted τ d 0=τ := by simp [tilted,expAtom,partBase]
  have T1 : tilted τ d b=actualT1 q := original_tilted_at_sq q m hm hmq hq
  have P0 := orientationPay_at_anchor (ρ:=ρ) (d:=d) (b:=b) (x:=0) τI b0 (Or.inl rfl)
  have P1 := orientationPay_at_anchor (ρ:=ρ) (d:=d) (b:=b) (x:=b) τI b0 (Or.inr rfl)
  rw [T0] at P0
  rw [T1] at P1
  simp only [sub_zero,one_mul] at P0
  have S00 : orientS ρ 0 0=1-ρ := by simp [orientS]
  have S0q : orientS ρ 0 q=1-q-ρ := by simp [orientS]
  have Sq0 : orientS ρ q 0=1-q-ρ := by simp [orientS]
  have Sqq : orientS ρ q q=(1-b)*(actualT1 q-ρ) := by
    unfold orientS actualT1 b
    field_simp [show 1+q≠0 by linarith]
    ring
  have E : (1-r)^2*(1-ρ)+2*r*(1-r)*(1-q-ρ)=(1-r^2)*(τ-ρ) := by
    have H : r*q=m := by dsimp [r]; field_simp
    unfold τ actualT0
    change (1-r)^2*(1-ρ)+2*r*(1-r)*(1-q-ρ)=(1-r^2)*(1-2*m/(1+r)-ρ)
    rw [← H]
    field_simp [r1.ne']
    ring
  change pairMean (fun f : Bool=>if f then r else 1-r)
      (fun i k : Bool=>orientationPolyPay τ ρ d b
        ((if i then q else 0)*(if k then q else 0))
        (orientS ρ (if i then q else 0) (if k then q else 0)))=_
  simp only [pairMean,Fintype.sum_bool,if_true,if_false,Bool.false_eq_true,mul_zero,zero_mul,S00,S0q,Sq0]
  change _ = (1-r^2)*KL τ ρ+r^2*(1-b)*KL (actualT1 q) ρ
  rw [Sqq]
  change _ = _
  have PZ (s : ℝ) : orientationPolyPay τ ρ d b 0 s=
      s*logOddsShift τ ρ d 0-rollingCost (quadraticCoef τ d b)
      (linearCoef τ ρ d b) (polyConstant τ ρ d b) 0 := by
    unfold orientationPolyPay
    ring
  rw [PZ] at P0
  simp_rw [show q*q=b by rfl,P1,PZ]
  have Q0 := congrArg (fun z : ℝ => (1-r^2)*z) P0
  have R0 := congrArg (fun z : ℝ => z*logOddsShift τ ρ d 0) E
  linear_combination Q0 + R0

end FranklV22YZEarlyOrientationPairMoments
#print axioms FranklV22YZEarlyOrientationPairMoments.exact_original_fitted_orientation_law
#print axioms FranklV22YZEarlyOrientationPairMoments.actual_orientation_polynomial_is_moments
