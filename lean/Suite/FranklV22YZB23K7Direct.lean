import Suite.FranklV22YZB23K6ActualQuotient
namespace FranklV22YZB23K7Direct
open Real Set Finset
open FranklV22YZB23K6Moment (b H H_series component)
open FranklV22YZB23K6Reciprocal (z)
open FranklV22YZB23K6ActualQuotient (V)
open FranklV22YZB22K5EntropyContact (D1 D2 D1_deriv D_deriv)
open FranklV22YZB22K5EntropyContact (D)
open FranklV22YZB22Support (coeff4 slopeG)
open FranklV22YZB18LiteralIdentity (M)

noncomputable def A (q : ℝ) := slopeG q+2*coeff4 q*q^2
noncomputable def H1 (q p : ℝ) := M*D1 p-A q+2*coeff4 q*p
noncomputable def H2 (q p : ℝ) := M*D2 p+2*coeff4 q
noncomputable def H12 (q p : ℝ) := M*(1/(1-p)-D1 p)-A q+4*coeff4 q*p

theorem H_deriv {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) : HasDerivAt (H q) (H1 q p) p := by
  have L := (((D_deriv P).const_mul M).sub ((hasDerivAt_id p).const_mul (A q))).add
    (((hasDerivAt_id p).pow 2).const_mul (coeff4 q))
  convert L using 1
  unfold H1
  simp only [id_eq,mul_one]
  ring

theorem H1_deriv {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) : HasDerivAt (H1 q) (H2 q p) p := by
  have L := (((D1_deriv P).const_mul M).sub_const (A q)).add
    ((hasDerivAt_id p).const_mul (2*coeff4 q))
  simpa [H2] using L

theorem H12_eq {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) : H12 q p=H1 q p+p*H2 q p := by
  unfold H12 H1 H2 D1 D2
  field_simp [P.1.ne',(sub_pos.mpr P.2).ne']
  <;> ring

theorem D1_series {p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasSum (fun n : ℕ=>p^n/(n+2:ℝ)) (D1 p) := by
  have L := Real.hasSum_pow_div_log_of_abs_lt_one (show |p|<1 by simpa [abs_of_pos P.1] using P.2)
  have T := (hasSum_nat_add_iff' 1).mpr L
  norm_num [sum_range_one,Nat.cast_add,add_assoc] at T
  have S := T.mul_right (1/p^2)
  convert S using 1
  · ext n
    have E : p^(n+1+1)=p^n*p^2 := by rw [show n+1+1=n+2 by omega,pow_add]
    rw [E]
    have N : (n:ℝ)+2≠0 := by positivity
    field_simp [P.1.ne',N]
    <;> ring
  · unfold D1
    ring

theorem geom_complement {p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasSum (fun n : ℕ=>(n+1:ℝ)*p^n/(n+2:ℝ)) (1/(1-p)-D1 p) := by
  have H := (hasSum_geometric_of_lt_one P.1.le P.2).sub (D1_series P)
  convert H using 1
  · ext n
    have N : (n:ℝ)+2≠0 := by positivity
    field_simp [N]
    ring
  · ring

theorem H1_series {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasSum (fun n : ℕ=>b q n*(n+1:ℝ)*p^n) (H1 q p) := by
  have B : HasSum (fun n : ℕ=>if n=0 then A q else 0) (A q) := by
    simpa [eq_comm] using hasSum_ite_eq (0:ℕ) (A q)
  have C : HasSum (fun n : ℕ=>if n=1 then 2*coeff4 q*p else 0) (2*coeff4 q*p) := by
    simpa [eq_comm] using hasSum_ite_eq (1:ℕ) (2*coeff4 q*p)
  convert (((D1_series P).mul_left M).sub B).add C using 1
  ext n
  simp only [b,Pi.add_apply,Pi.sub_apply,A]
  by_cases E : n=0
  · subst n; norm_num; ring
  by_cases E : n=1
  · subst n; norm_num; ring
  simp [*]
  have L : (n:ℝ)+1≠0 := by positivity
  have J : (n:ℝ)+2≠0 := by positivity
  field_simp [L,J] <;> ring

theorem H12_series {q p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasSum (fun n : ℕ=>b q n*(n+1:ℝ)^2*p^n) (H12 q p) := by
  have B : HasSum (fun n : ℕ=>if n=0 then A q else 0) (A q) := by
    simpa [eq_comm] using hasSum_ite_eq (0:ℕ) (A q)
  have C : HasSum (fun n : ℕ=>if n=1 then 4*coeff4 q*p else 0) (4*coeff4 q*p) := by
    simpa [eq_comm] using hasSum_ite_eq (1:ℕ) (4*coeff4 q*p)
  convert (((geom_complement P).mul_left M).sub B).add C using 1
  ext n
  simp only [b,Pi.add_apply,Pi.sub_apply,A]
  by_cases E : n=0
  · subst n; norm_num; ring
  by_cases E : n=1
  · subst n; norm_num; ring
  simp [*]
  have L : (n:ℝ)+1≠0 := by positivity
  have J : (n:ℝ)+2≠0 := by positivity
  field_simp [L,J] <;> ring

noncomputable def directV (q x : ℝ) :=
  H q (x^2)-2*H q (q*x)+H q (q^2)-2*z q x*(x*H1 q (q*x)-q*H1 q (q^2))+(z q x)^2*H12 q (q^2)

theorem square_legal {q : ℝ} (Q : q∈Ioo (0:ℝ) 1) : q^2∈Ioo (0:ℝ) 1 :=
  ⟨sq_pos_of_pos Q.1,pow_lt_one₀ Q.1.le Q.2 two_ne_zero⟩

theorem actual_directV {q x : ℝ} (Q : q∈Ioo (0:ℝ) 1) (X : x∈Ioo (0:ℝ) 1) :
    V q x=directV q x := by
  have C : q*x∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos Q.1 X.1,by nlinarith [mul_pos (sub_pos.mpr Q.2) X.1,X.2]⟩
  have E1 := ((H_series (q:=q) (square_legal X)).sub ((H_series (q:=q) C).mul_left 2)).add
    (H_series (q:=q) (square_legal Q))
  have E2 := (((H1_series (q:=q) C).mul_left x).sub
     ((H1_series (q:=q) (square_legal Q)).mul_left q)).mul_left (2*z q x)
  have E3 := (H12_series (q:=q) (square_legal Q)).mul_left ((z q x)^2)
  have E := E1.sub E2 |>.add E3
  have T : HasSum (fun n : ℕ=>b q n*(component (n+1) q x)^2) (directV q x) := by
    convert E using 1
    ext n
    simp only [Pi.add_apply,Pi.sub_apply,component,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
      mul_pow,pow_succ,pow_mul]
    ring
  exact T.tsum_eq
end FranklV22YZB23K7Direct
#print axioms FranklV22YZB23K7Direct.H12_eq
#print axioms FranklV22YZB23K7Direct.actual_directV

