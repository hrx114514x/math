import Suite.FranklV22YZB23K6CommonBranchNumerics
namespace FranklV22YZB23K6CommonCurvature
open Real Set Filter
open FranklV22YZB23K6CommonBranch
open FranklV22YZB23K6CommonBranchNumerics (actual_K6_first_common_branch)
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklV22YZB23K6Reciprocal (a1 log_neg')
open FranklV22YZB23K6Moment (a2 a1_deriv gamma gamma1 gamma2 gamma_deriv gamma1_deriv)
open FranklV22YZLateS30RawAccount (originalK originalL)
noncomputable def g1 (x : ℝ) := a1 (x^2)*(2*x)
noncomputable def g2 (x : ℝ) := a2 (x^2)*(2*x)^2+2*a1 (x^2)
noncomputable def root1 (q x : ℝ) := √(g q)*g1 x/√(g x)
noncomputable def root2 (q x : ℝ) :=
  √(g q)*(g2 x/√(g x)-(g1 x)^2/(2*(√(g x))^3))

theorem sq_legal {x : ℝ} (X : x∈Ioo (0:ℝ) 1) : x^2∈Ioo (0:ℝ) 1 :=
  ⟨sq_pos_of_pos X.1,pow_lt_one₀ X.1.le X.2 two_ne_zero⟩

theorem g_deriv {x : ℝ} (X : x∈Ioo (0:ℝ) 1) : HasDerivAt g (g1 x) x := by
  have H := (A0_derivative _ (sq_legal X)).comp (h:=fun u : ℝ=>u^2) x ((hasDerivAt_id x).pow 2)
  unfold g g1 a1
  simpa only [id_eq,Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one] using H.sub_const originalK

theorem g1_deriv {x : ℝ} (X : x∈Ioo (0:ℝ) 1) : HasDerivAt g1 (g2 x) x := by
  have H := (a1_deriv (sq_legal X)).comp (h:=fun u : ℝ=>u^2) x ((hasDerivAt_id x).pow 2)
  convert H.mul ((hasDerivAt_id x).const_mul (2:ℝ)) using 1
  unfold g2
  simp only [id_eq,mul_one,Function.comp_apply]
  ring

theorem sqrtg_deriv {x : ℝ} (X : x∈Ioo (0:ℝ) 1) (G : 0<g x) :
    HasDerivAt (fun u=>√(g u)) (g1 x/(2*√(g x))) x := by
  convert (hasDerivAt_sqrt G.ne').comp x (g_deriv X) using 1
  ring

theorem root_deriv {q x : ℝ} (X : x∈Ioo (0:ℝ) 1) (G : 0<g x) :
    HasDerivAt (root q) (root1 q x) x := by
  convert (sqrtg_deriv X G).const_mul (2*√(g q)) using 1
  have H := (sqrt_pos.mpr G).ne'
  unfold root1
  field_simp
  <;> ring

theorem root1_deriv {q x : ℝ} (X : x∈Ioo (0:ℝ) 1) (G : 0<g x) :
    HasDerivAt (root1 q) (root2 q x) x := by
  have H := (sqrt_pos.mpr G).ne'
  convert ((g1_deriv X).const_mul √(g q)).div (sqrtg_deriv X G) H using 1
  unfold root2
  field_simp
  rw [←sq_sqrt G.le]
  simp only [sqrt_sq (sqrt_nonneg _)]
  ring

noncomputable def rho (q : ℝ) :=
  (2*q*gamma1 q (q^2)+2*originalL*q*a1 (q^2))/a1 q
noncomputable def U (q x : ℝ) :=
  2*(gamma q (q*x)-gamma q (q^2))+originalL*(common q x-common q q)-rho q*(A0 x-A0 q)
noncomputable def U1 (q x : ℝ) :=
  2*q*gamma1 q (q*x)+originalL*root1 q x-rho q*a1 x
noncomputable def U2 (q x : ℝ) :=
  2*q^2*gamma2 q (q*x)+originalL*root2 q x-rho q*a2 x

theorem U_deriv {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) (X : |x-q|<0.012) :
    HasDerivAt (U q) (U1 q x) x := by
  have X' := abs_lt.mp X
  have O : x∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1,X'.1],by linarith [Q.2,X'.2]⟩
  have J : q*x∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos (by linarith [Q.1]) O.1,by nlinarith [mul_pos (show 0<1-q by linarith [Q.2]) O.1,O.2]⟩
  have G := (actual_K6_first_common_branch Q X.le).2
  have C : HasDerivAt (common q) (root1 q x) x := by
    apply (root_deriv O G).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show q-0.012<x by linarith [X'.1]) (show x<q+0.012 by linarith [X'.2])] with v V
    have B : |v-q|≤0.012 := abs_le.mpr ⟨by linarith [V.1],by linarith [V.2]⟩
    exact (actual_K6_first_common_branch Q B).1
  have B := (gamma_deriv (q:=q) J).comp (h:=fun u : ℝ=>q*u) x ((hasDerivAt_id x).const_mul q)
  have H := (((B.sub_const (gamma q (q^2))).const_mul 2).add
      ((C.sub_const (common q q)).const_mul originalL)).sub
      (((A0_derivative x O).sub_const (A0 q)).const_mul (rho q))
  convert H using 1
  unfold U1 a1
  simp only [mul_one]
  ring

theorem U1_deriv {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) (X : |x-q|<0.012) :
    HasDerivAt (U1 q) (U2 q x) x := by
  have X' := abs_lt.mp X
  have O : x∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1,X'.1],by linarith [Q.2,X'.2]⟩
  have J : q*x∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos (by linarith [Q.1]) O.1,by nlinarith [mul_pos (show 0<1-q by linarith [Q.2]) O.1,O.2]⟩
  have G := (actual_K6_first_common_branch Q X.le).2
  have B := (gamma1_deriv (q:=q) J).comp (h:=fun u : ℝ=>q*u) x ((hasDerivAt_id x).const_mul q)
  have H := ((B.const_mul (2*q)).add ((root1_deriv (q:=q) O G).const_mul originalL)).sub
    ((a1_deriv O).const_mul (rho q))
  convert H using 1
  unfold U2
  simp only [mul_one]
  ring

theorem actual_U_second {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) (X : |x-q|<0.012) :
    HasDerivAt (deriv (U q)) (U2 q x) x := by
  apply (U1_deriv Q X).congr_of_eventuallyEq
  obtain ⟨A,B⟩ := abs_lt.mp X
  filter_upwards [Ioo_mem_nhds (show q-0.012<x by linarith) (show x<q+0.012 by linarith)] with v V
  have B : |v-q|<0.012 := abs_lt.mpr ⟨by linarith [V.1],by linarith [V.2]⟩
  exact (U_deriv Q B).deriv

theorem U_contact {q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) :
    U q q=0 ∧ U1 q q=0 := by
  have O : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have A : a1 q≠0 := div_ne_zero (log_neg' O).ne (pow_ne_zero _ O.1.ne')
  have B := (sqrt_pos.mpr (actual_K6_first_common_branch (x:=q) Q (by norm_num)).2).ne'
  constructor
  · simp [U,pow_two]
  · unfold U1 root1 g1 rho
    rw [←pow_two q]
    field_simp
    <;> ring
end FranklV22YZB23K6CommonCurvature
#print axioms FranklV22YZB23K6CommonCurvature.actual_U_second
#print axioms FranklV22YZB23K6CommonCurvature.U_contact

