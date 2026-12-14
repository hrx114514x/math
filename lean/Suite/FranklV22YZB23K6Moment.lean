import Suite.FranklV22YZB23K6Reciprocal
import Suite.FranklV22YZB22K5EntropyContact
import Suite.FranklV22ShiftEntropySeries
namespace FranklV22YZB23K6Moment
open Real Set Finset
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklV22YZB23K6Reciprocal (a1 z log_neg')
open FranklV22YZB22K5EntropyContact (D K5_entropy_factor)
open FranklV22YZB22Support (baseG slopeG coeff4 GH4)
open FranklV22YZB18LiteralIdentity (M)

noncomputable def a2 (x : ℝ) := -1/((1-x)*x^2)-2*log (1-x)/x^3

theorem a1_deriv {x : ℝ} (X : x∈Ioo (0:ℝ) 1) :
    HasDerivAt a1 (a2 x) x := by
  have A := ((hasDerivAt_id x).const_sub (1:ℝ)).log (sub_pos.mpr X.2).ne'
  have B := (hasDerivAt_id x).pow 2
  convert A.div B (pow_ne_zero _ X.1.ne') using 1
  unfold a2
  simp only [id_eq,mul_one]
  field_simp [X.1.ne',(sub_pos.mpr X.2).ne']
  <;> ring

noncomputable def component (n : ℕ) (q x : ℝ) :=
  x^n-q^n-(n:ℝ)*q^(n-1)*z q x
noncomputable def component1 (n : ℕ) (q x : ℝ) :=
  (n:ℝ)*x^(n-1)-(n:ℝ)*q^(n-1)*(a1 x/a1 q)
noncomputable def component2 (n : ℕ) (q x : ℝ) :=
  (n:ℝ)*((n-1:ℕ):ℝ)*x^(n-1-1)-(n:ℝ)*q^(n-1)*(a2 x/a1 q)

theorem component_deriv (n : ℕ) {q x : ℝ} (X : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (component n q) (component1 n q x) x := by
  have H := (((hasDerivAt_id x).pow n).sub_const (q^n)).sub
    ((((A0_derivative x X).sub_const (A0 q)).div_const (a1 q)).const_mul ((n:ℝ)*q^(n-1)))
  simpa [component,component1,z,a1] using H

theorem component1_deriv (n : ℕ) {q x : ℝ} (X : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (component1 n q) (component2 n q x) x := by
  have H := (((hasDerivAt_id x).pow (n-1)).const_mul (n:ℝ)).sub
    (((a1_deriv X).div_const (a1 q)).const_mul ((n:ℝ)*q^(n-1)))
  change HasDerivAt (fun u => (n:ℝ)*u^(n-1)-(n:ℝ)*q^(n-1)*(a1 u/a1 q)) (component2 n q x) x
  simpa [component2,mul_assoc] using H

theorem component_contact (n : ℕ) {q : ℝ} (Q : q∈Ioo (0:ℝ) 1) :
    component n q q=0 ∧ component1 n q q=0 := by
  have Z : a1 q≠0 := div_ne_zero (log_neg' Q).ne (pow_ne_zero _ Q.1.ne')
  simp [component,component1,z,Z]

noncomputable def H (q p : ℝ) :=
  M*D p-(slopeG q+2*coeff4 q*q^2)*p+coeff4 q*p^2

/-- Index n is the original moment j=n+1. -/
noncomputable def b (q : ℝ) (n : ℕ) :=
  M/((n+1:ℝ)*(n+2)) -
  (if n=0 then slopeG q+2*coeff4 q*q^2 else 0) +
  (if n=1 then coeff4 q else 0)

theorem D_series {p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasSum (fun n : ℕ=>p^(n+1)/((n+1:ℝ)*(n+2))) (D p) := by
  have S := (FranklV22ShiftEntropySeries.binary_series P.1.le P.2).mul_right (1/p)
  convert S using 1
  · ext n
    rw [show p^(n+2)=p^(n+1)*p by rw [pow_succ]]
    have N : (n:ℝ)+1≠0 := by positivity
    have W : (n:ℝ)+2≠0 := by positivity
    field_simp [P.1.ne',N,W]
    <;> ring
  · rw [D,if_neg P.1.ne']
    field_simp [P.1.ne']
    <;> ring

theorem H_series {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasSum (fun n : ℕ => b q n*p^(n+1)) (H q p) := by
  have A := (D_series P).mul_left M
  let C := slopeG q+2*coeff4 q*q^2
  have B : HasSum (fun n : ℕ=>if n=0 then C*p else 0) (C*p) := by
    simpa [eq_comm] using (hasSum_ite_eq (0:ℕ) (C*p))
  have E : HasSum (fun n : ℕ=>if n=1 then coeff4 q*p^2 else 0) (coeff4 q*p^2) := by
    simpa [eq_comm] using (hasSum_ite_eq (1:ℕ) (coeff4 q*p^2))
  convert (A.sub B).add E using 1
  ext n
  simp only [b,Pi.add_apply,Pi.sub_apply,C]
  by_cases E0 : n=0
  · subst n
    norm_num
    ring
  by_cases E1 : n=1
  · subst n
    norm_num
    ring
  simp [E0,E1]
  ring

theorem b_zero (q : ℝ) : b q 0=M/2-slopeG q-2*coeff4 q*q^2 := by
  norm_num [b]
  ring

noncomputable def gamma (q p : ℝ) := M*A0 p+GH4 q p

theorem gamma_split {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    gamma q p=M+baseG q-slopeG q*q^2-coeff4 q*q^4-M*log p-H q p := by
  have E := K5_entropy_factor ⟨P.1,P.2.le⟩
  unfold gamma A0 GH4 H
  rw [E]
  field_simp [P.1.ne']
  <;> ring

noncomputable def headV2 (q x : ℝ) := ∑ n ∈ range 23, b q n*(component2 (n+1) q x)^2

theorem headV2_exact {q x : ℝ} (X : x∈Ioo (0:ℝ) 1) :
    headV2 q x = ∑ n ∈ range 23, b q n*(deriv (deriv (component (n+1) q)) x)^2 := by
  apply sum_congr rfl
  intro n _
  have J : HasDerivAt (deriv (component (n+1) q)) (component2 (n+1) q x) x := by
    apply (component1_deriv (n+1) (q:=q) X).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds X.1 X.2] with p P
    exact (component_deriv (n+1) (q:=q) P).deriv
  rw [J.deriv]

noncomputable def gamma1 (q p : ℝ) := M*a1 p+slopeG q-2*coeff4 q*(p-q^2)
noncomputable def gamma2 (q p : ℝ) := M*a2 p-2*coeff4 q

theorem gamma_deriv {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (gamma q) (gamma1 q p) p := by
  have A := (A0_derivative p P).const_mul M
  have J := (hasDerivAt_id p).sub_const (q^2)
  have B := ((J.const_mul (slopeG q)).const_add (baseG q)).sub
    ((J.pow 2).const_mul (coeff4 q))
  convert A.add B using 1
  unfold gamma1 a1
  simp only [mul_one,id_eq]
  ring

theorem gamma1_deriv {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (gamma1 q) (gamma2 q p) p := by
  have A := ((a1_deriv P).const_mul M).add_const (slopeG q)
  have B := ((hasDerivAt_id p).sub_const (q^2)).const_mul (2*coeff4 q)
  convert A.sub B using 1
  simp [gamma2]

end FranklV22YZB23K6Moment
#print axioms FranklV22YZB23K6Moment.component1_deriv
#print axioms FranklV22YZB23K6Moment.H_series
#print axioms FranklV22YZB23K6Moment.gamma_split
#print axioms FranklV22YZB23K6Moment.headV2_exact
#print axioms FranklV22YZB23K6Moment.gamma1_deriv
