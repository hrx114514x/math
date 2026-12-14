import Suite.FranklV22YZB23K6MomentTaylor
import Suite.FranklV22YZB23K6PositiveMoment
import Suite.FranklV22YZB23K6ActualReciprocal
import Suite.FranklV22YZB23K6ActualU2FastFullFit
import Suite.FranklV22YZB23K6ActualMomentFull
import Suite.FranklV22YZB21K2Whole
namespace FranklV22YZB23K6ActualQuotient
open Real Set Filter
open scoped Topology
open Finset (range)
open FranklV22YZB23K6Moment (b component component2)
open FranklV22YZB23K6MomentTaylor (finite_weighted_taylor_square convex_quadratic_from_derivatives)
open FranklV22YZB23K6PositiveMoment (actual_b_nonneg)
open FranklV22YZB23K6ActualMomentTail (actual_K6_v2_tail)
open FranklV22YZB23K6ActualMomentFull (v2 actual_K6_v2 original_w_bounds)
open FranklV22YZB23K6Reciprocal (R R1 R2 R_deriv R1_deriv contact R_strict)
open FranklV22YZB23K6ActualReciprocal (actual_K6_reciprocal_curvature)
open FranklV22YZB23K6CommonCurvature (U U_contact)
open FranklV22YZB23K6ActualU2FastFullFit (actual_K6_full_fit_quadratic_lower)
open FranklV22YZB21K2Whole (original_K2_full_base_slice)
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)

noncomputable def V (q x : ℝ) := ∑' n : ℕ,b q n*(component (n+1) q x)^2
noncomputable def w (q : ℝ) := 1/sourceS-1/q

theorem band_mem {q x : ℝ} : x∈Icc (q-0.012) (q+0.012) ↔ |x-q|≤0.012 := by
  rw [abs_le]
  constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
theorem band_legal {q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) :
    Icc (q-0.012) (q+0.012)⊆Ioo (0:ℝ) 1 := by
  intro y Y
  exact ⟨by linarith [Q.1,Y.1],by linarith [Q.2,Y.2]⟩

theorem actual_V_fourth_order {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : |x-q|≤0.012) :
    Summable (fun n : ℕ=>b q n*(component (n+1) q x)^2) ∧
    V q x≤(110.05:ℝ)*(x-q)^4/4 := by
  let F := fun n : ℕ=>b q n*(component (n+1) q x)^2
  let F2 := fun y (n : ℕ)=>b q n*(component2 (n+1) q y)^2
  have F0 : ∀ n,0≤F n := fun n=>mul_nonneg (actual_b_nonneg Q n) (sq_nonneg _)
  have B (n : ℕ) : ∑ j∈range n,F j≤(110.05:ℝ)*(x-q)^4/4 := by
    apply finite_weighted_taylor_square n ((band_mem (q:=q) (x:=q)).mpr (by norm_num))
      (band_mem.mpr X) (band_legal Q) (b q) (fun j _=>actual_b_nonneg Q j) (by norm_num)
    intro y Y
    have Y' := band_mem.mp Y
    have G : Summable (F2 y) :=
      (summable_nat_add_iff 23).mp (by simpa only [F2,Nat.add_assoc] using (actual_K6_v2_tail Q Y').1)
    exact (G.sum_le_tsum _ (fun j _=>mul_nonneg (actual_b_nonneg Q j) (sq_nonneg _))).trans
      (actual_K6_v2 Q Y').le
  have G : Summable F := summable_of_sum_range_le F0 B
  refine ⟨G,?_⟩
  exact le_of_tendsto' G.hasSum.tendsto_sum_nat B

theorem actual_R_quadratic {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : |x-q|≤0.012) : (5/2:ℝ)*(x-q)^2≤R q x := by
  let S := Icc (q-0.012) (q+0.012)
  have Qs : q∈S := band_mem.mpr (by norm_num)
  have Xs : x∈S := band_mem.mpr X
  have Q' := band_legal Q Qs
  have F (y : ℝ) (Y : y∈S) := R_deriv Q' (band_legal Q Y)
  have G (y : ℝ) (Y : y∈S) : HasDerivAt (deriv (R q)) (R2 q y) y := by
    have L := band_legal Q Y
    apply (R1_deriv Q' L).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds L.1 L.2] with v V
    exact (R_deriv Q' V).deriv
  exact convex_quadratic_from_derivatives (convex_Icc _ _) Qs Xs (contact Q').1 (contact Q').2 F G
    (fun y Y=>(actual_K6_reciprocal_curvature Q (band_mem.mp Y)).le)

open FranklV22YZB23K6CommonBranch (root common)
open FranklV22YZB23K6CommonBranchNumerics (actual_K6_first_common_branch)
open FranklV22YZB23K6CommonCurvature (rho U1 U2 root_deriv root1_deriv)
open FranklV22YZB23K6Moment (gamma gamma_deriv gamma1_deriv a1_deriv)
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklV22YZLateS30RawAccount (originalL)
open FranklV22YZB23K6ActualU2FastFullFit (actual_full_fit_U2_gt_five)

noncomputable def Uroot (q x : ℝ) :=
  2*(gamma q (q*x)-gamma q (q^2))+originalL*(root q x-common q q)-rho q*(A0 x-A0 q)

theorem Uroot_eq {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) (X : |x-q|≤0.012) : Uroot q x=U q x := by
  unfold Uroot U
  rw [(actual_K6_first_common_branch Q X).1]

theorem actual_U_quadratic_closed {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) (X : |x-q|≤0.012) :
    (5/2:ℝ)*(x-q)^2≤U q x := by
  rw [←Uroot_eq Q X]
  let S := Icc (q-0.012) (q+0.012)
  have QS : q∈S := band_mem.mpr (by norm_num)
  have XS : x∈S := band_mem.mpr X
  have FD (y : ℝ) (Y : y∈S) : HasDerivAt (Uroot q) (U1 q y) y := by
    have O := band_legal Q Y
    have J : q*y∈Ioo (0:ℝ) 1 := ⟨mul_pos (by linarith [Q.1]) O.1,
      by nlinarith [mul_pos (show 0<1-q by linarith [Q.2]) O.1,O.2]⟩
    have G := (actual_K6_first_common_branch Q (band_mem.mp Y)).2
    have B := (gamma_deriv (q:=q) J).comp (h:=fun u : ℝ=>q*u) y ((hasDerivAt_id y).const_mul q)
    have H := (((B.sub_const (gamma q (q^2))).const_mul 2).add
      (((root_deriv (q:=q) O G).sub_const (common q q)).const_mul originalL)).sub
      (((A0_derivative y O).sub_const (A0 q)).const_mul (rho q))
    convert H using 1
    unfold U1 FranklV22YZB23K6Reciprocal.a1
    simp only [mul_one]
    ring
  have D2 (y : ℝ) (Y : y∈S) : HasDerivAt (deriv (Uroot q)) (U2 q y) y := by
    -- This is only needed on the interior by the general convexity argument.
    have O := band_legal Q Y
    have G := (actual_K6_first_common_branch Q (band_mem.mp Y)).2
    have H : ∀ᶠ v in 𝓝 y, v∈Ioo (0:ℝ) 1 ∧ 0<FranklV22YZB23K6CommonBranch.g v := by
      have C := (FranklV22YZB23K6CommonCurvature.g_deriv O).continuousAt
      exact (show ∀ᶠ v in 𝓝 y, v∈Ioo (0:ℝ) 1 from Ioo_mem_nhds O.1 O.2).and
        (C (Ioi_mem_nhds G))
    have J : q*y∈Ioo (0:ℝ) 1 := ⟨mul_pos (by linarith [Q.1]) O.1,
      by nlinarith [mul_pos (show 0<1-q by linarith [Q.2]) O.1,O.2]⟩
    have B := (gamma1_deriv (q:=q) J).comp (h:=fun u : ℝ=>q*u) y ((hasDerivAt_id y).const_mul q)
    have K := ((B.const_mul (2*q)).add ((root1_deriv (q:=q) O G).const_mul originalL)).sub
      ((a1_deriv O).const_mul (rho q))
    have A : HasDerivAt (U1 q) (U2 q y) y := by
      convert K using 1
      unfold U2
      simp only [mul_one]
      ring
    apply A.congr_of_eventuallyEq
    filter_upwards [H] with v V
    have Jv : q*v∈Ioo (0:ℝ) 1 := ⟨mul_pos (by linarith [Q.1]) V.1.1,
      by nlinarith [mul_pos (show 0<1-q by linarith [Q.2]) V.1.1,V.1.2]⟩
    have Bv := (gamma_deriv (q:=q) Jv).comp (h:=fun u : ℝ=>q*u) v ((hasDerivAt_id v).const_mul q)
    have Hv := (((Bv.sub_const (gamma q (q^2))).const_mul 2).add
      (((root_deriv (q:=q) V.1 V.2).sub_const (common q q)).const_mul originalL)).sub
      (((A0_derivative v V.1).sub_const (A0 q)).const_mul (rho q))
    have Fv : HasDerivAt (Uroot q) (U1 q v) v := by
      convert Hv using 1
      unfold U1 FranklV22YZB23K6Reciprocal.a1
      simp only [mul_one]
      ring
    exact Fv.deriv
  have F0 : Uroot q q=0 := (Uroot_eq Q (by norm_num)).trans (U_contact Q).1
  exact convex_quadratic_from_derivatives (convex_Icc _ _) QS XS F0 (U_contact Q).2 FD D2
    (fun y Y=>(actual_full_fit_U2_gt_five Q (band_mem.mp Y)).le)

theorem actual_K6_contact_quotient {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : |x-q|≤0.012) :
    (0.14910:ℝ)*(x-q)^2/2≤U q x-w q*V q x/R q x := by
  have A := actual_U_quadratic_closed Q X
  rcases eq_or_ne x q with rfl|N
  · have QR := band_legal Q (band_mem.mpr X)
    simp [(U_contact Q).1,(contact QR).1]
  have R0 : 0<R q x :=
    (mul_pos (by norm_num : (0:ℝ)<5/2) (sq_pos_of_ne_zero (sub_ne_zero.mpr N))).trans_le
      (actual_R_quadratic Q X)
  obtain ⟨W,W'⟩ := original_w_bounds Q
  change 0≤w q at W
  change w q<0.21 at W'
  have V1 := (actual_V_fourth_order Q X).2
  have S : 0≤(x-q)^2 := sq_nonneg _
  have B : w q*V q x/R q x≤(0.21:ℝ)*110.05/10*(x-q)^2 := by
    apply (div_le_iff₀ R0).mpr
    have P := mul_le_mul_of_nonneg_left V1 W
    have P' := mul_le_mul_of_nonneg_right W'.le (by positivity : 0≤(110.05:ℝ)*(x-q)^4/4)
    have R' := mul_le_mul_of_nonneg_left (actual_R_quadratic Q X)
      (by positivity : 0≤(0.21:ℝ)*110.05/10*(x-q)^2)
    nlinarith only [P,P',R']
  linarith only [A,B,S]

theorem actual_K6_contact_B45 {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : |x-q|≤0.012) :
    (0.000075:ℝ)<S2 sourceS q/sourceS^2-0.000010*w q+
      U q x-w q*V q x/R q x+0.000010*R q x := by
  have C := actual_K6_contact_quotient Q X
  have R0 : 0≤R q x := (by positivity : 0≤(5/2:ℝ)*(x-q)^2).trans (actual_R_quadratic Q X)
  have W := (original_w_bounds Q).2
  change w q<0.21 at W
  have H := original_K2_full_base_slice ⟨Q.1,by linarith [Q.2]⟩
  have T := (div_lt_div_iff_of_pos_right (by norm_num [sourceS] : 0<sourceS^2)).mpr H
  norm_num [sourceS] at T ⊢
  linarith only [C,R0,W,T,sq_nonneg (x-q)]

end FranklV22YZB23K6ActualQuotient
#print axioms FranklV22YZB23K6ActualQuotient.actual_V_fourth_order
#print axioms FranklV22YZB23K6ActualQuotient.actual_K6_contact_quotient
#print axioms FranklV22YZB23K6ActualQuotient.actual_K6_contact_B45

