import Suite.FranklV22YZExteriorPrices
import Suite.FranklV22YZLateS30RawPayments

namespace FranklV22YZExteriorEntropyPoly
open Finset Set Real
open FranklV22YZExteriorPrices (hN dN bN)
open scoped BigOperators
noncomputable def term (j : ℕ) (x : ℝ) :=
  (1-(1-2*x)^(2*(j+1)))/((2*((j:ℝ)+1))*(2*(j:ℝ)+1))
noncomputable def H (N : ℕ) (x : ℝ) := ∑ j∈range N,term j x
noncomputable def D (N : ℕ) : ℝ := dN N
noncomputable def B (N : ℕ) (C : ℝ) := H N (C^3)/C^3

theorem H_cast (N : ℕ) (x : ℚ) : ((hN N x : ℚ):ℝ)=H N x := by
  unfold hN H term
  push_cast
  rfl

theorem B_cast (N : ℕ) (C : ℚ) : ((bN N C : ℚ):ℝ)=B N C := by
  unfold bN B
  rw [Rat.cast_div,Rat.cast_pow,H_cast,Rat.cast_pow]

theorem H_zero (N : ℕ) : H N 0=0 := by simp [H,term]
theorem H_one (N : ℕ) : H N 1=0 := by
  unfold H
  apply sum_eq_zero
  intro j _
  unfold term
  have E : (1-2*(1:ℝ))^(2*(j+1))=1 := by
    rw [show 1-2*(1:ℝ)= -1 by norm_num,pow_mul]
    norm_num
  rw [E,sub_self,zero_div]

theorem term_concave (j : ℕ) : ConcaveOn ℝ (Icc 0 1) (term j) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ a b ha hb hab
  have V : ConvexOn ℝ (Set.univ : Set ℝ) (fun t=>t^(2*(j+1))) :=
    (show Even (2*(j+1)) from ⟨j+1,by omega⟩).convexOn_pow
  have W := V.2 (mem_univ (1-2*x)) (mem_univ (1-2*y)) ha hb hab
  simp only [smul_eq_mul] at W ⊢
  have E : a*(1-2*x)+b*(1-2*y)=1-2*(a*x+b*y) := by nlinarith only [hab]
  rw [E] at W
  let Q := (2*((j:ℝ)+1))*(2*(j:ℝ)+1)
  have Q0 : 0<Q := by dsimp [Q]; positivity
  unfold term
  change a*((1-(1-2*x)^(2*(j+1)))/Q)+b*((1-(1-2*y)^(2*(j+1)))/Q)≤
    (1-(1-2*(a*x+b*y))^(2*(j+1)))/Q
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ Q0.le
  nlinarith only [W,hab]

theorem H_concave (N : ℕ) : ConcaveOn ℝ (Icc 0 1) (H N) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [H,smul_eq_mul,Finset.mul_sum,←sum_add_distrib]
  exact sum_le_sum (fun j _=>(term_concave j).2 hx hy ha hb hab)

noncomputable def rate (j : ℕ) := 2/(2*(j:ℝ)+1)
theorem term_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (term j) (rate j*(1-2*x)^(2*j+1)) x := by
  have K : HasDerivAt (fun x : ℝ=>1-2*x) (-2) x := by
    convert (((hasDerivAt_id x).const_mul (2:ℝ)).const_sub 1) using 1 <;> simp
  have V := ((K.pow (2*(j+1))).const_sub 1).div_const ((2*((j:ℝ)+1))*(2*(j:ℝ)+1))
  convert V using 1
  rw [show 2*(j+1)-1=2*j+1 by omega]
  push_cast
  unfold rate
  have J : 0≤(j:ℝ) := Nat.cast_nonneg _
  field_simp [show (2*(j:ℝ)+1) ≠ 0 by positivity,show (2*((j:ℝ)+1)) ≠ 0 by positivity]
  <;> ring

theorem term_abs_bound (j : ℕ) {x y : ℝ} (X : x∈Icc (0:ℝ) 1) (Y : y∈Icc (0:ℝ) 1) :
    |term j y-term j x| ≤ rate j*|y-x| := by
  have Q := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f:=term j) (fun z _=>(term_deriv j z).differentiableAt)
    (fun z Z=>by
      rw [(term_deriv j z).deriv,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤rate j by unfold rate; positivity),abs_pow]
      have W : |1-2*z|≤1 := abs_le.mpr ⟨by linarith [Z.2],by linarith [Z.1]⟩
      exact mul_le_of_le_one_right (by unfold rate; positivity)
        (pow_le_one₀ (abs_nonneg _) W)) X Y
  simpa only [Real.norm_eq_abs] using Q

theorem H_abs_bound (N : ℕ) {x y : ℝ} (X : x∈Icc (0:ℝ) 1) (Y : y∈Icc (0:ℝ) 1) :
    |H N y-H N x| ≤ D N*|y-x| := by
  have S : D N=∑ j∈range N,rate j := by
    unfold D dN rate
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [H,H,←sum_sub_distrib,S,Finset.sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _=>term_abs_bound j X Y))
end FranklV22YZExteriorEntropyPoly
#print axioms FranklV22YZExteriorEntropyPoly.H_abs_bound

