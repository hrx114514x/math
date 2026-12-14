import Suite.FranklV22YZEarlyTangent
namespace FranklV22YZB23K6Reciprocal
open Real Set
open FranklV22YZEarlyTangent (A0 A0_derivative)

noncomputable def a1 (x : ℝ) := log (1-x)/x^2
noncomputable def z (q x : ℝ) := (A0 x-A0 q)/a1 q
noncomputable def R (q x : ℝ) := 1/x-1/q+z q x/q^2
noncomputable def R1 (q x : ℝ) := (log (1-x)/log (1-q)-1)/x^2
noncomputable def R2 (q x : ℝ) :=
  -(1/((1-x)*log (1-q)*x^2))-2*(log (1-x)/log (1-q)-1)/x^3

theorem log_neg' {q : ℝ} (Q : q∈Ioo (0:ℝ) 1) : log (1-q)<0 :=
  log_neg (sub_pos.mpr Q.2) (by linarith [Q.1])

theorem R_deriv {q x : ℝ} (Q : q∈Ioo (0:ℝ) 1) (X : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (R q) (R1 q x) x := by
  have L := (((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id x) X.1.ne').sub_const (1/q)).add
    ((((A0_derivative x X).sub_const (A0 q)).div_const (a1 q)).div_const (q^2))
  convert L using 1
  unfold R1 a1
  simp only [zero_mul,zero_sub,id_eq,mul_one]
  field_simp [X.1.ne',Q.1.ne',(log_neg' Q).ne]
  <;> ring

theorem R1_deriv {q x : ℝ} (Q : q∈Ioo (0:ℝ) 1) (X : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (R1 q) (R2 q x) x := by
  have H := (((((hasDerivAt_id x).const_sub (1:ℝ)).log (sub_pos.mpr X.2).ne').div_const
    (log (1-q))).sub_const (1:ℝ)).div ((hasDerivAt_id x).pow 2) (pow_ne_zero _ X.1.ne')
  convert H using 1
  unfold R2
  simp only [id_eq,mul_one]
  field_simp [X.1.ne',(sub_pos.mpr X.2).ne',(log_neg' Q).ne]
  <;> ring

theorem contact {q : ℝ} (Q : q∈Ioo (0:ℝ) 1) : R q q=0 ∧ R1 q q=0 := by
  simp [R,R1,z,(log_neg' Q).ne]

theorem R1_pos {q x : ℝ} (Q : q∈Ioo (0:ℝ) 1) (X : x∈Ioo (0:ℝ) 1) (L : q<x) :
    0<R1 q x := by
  have H := Real.strictMonoOn_log (show 1-x∈Ioi (0:ℝ) from sub_pos.mpr X.2)
    (show 1-q∈Ioi (0:ℝ) from sub_pos.mpr Q.2) (by linarith)
  have J := (lt_div_iff_of_neg (log_neg' Q)).mpr (by simpa using H : log (1-x)<1*log (1-q))
  exact div_pos (sub_pos.mpr J) (sq_pos_of_pos X.1)

theorem R1_neg {q x : ℝ} (Q : q∈Ioo (0:ℝ) 1) (X : x∈Ioo (0:ℝ) 1) (L : x<q) :
    R1 q x<0 := by
  have H := Real.strictMonoOn_log (show 1-q∈Ioi (0:ℝ) from sub_pos.mpr Q.2)
    (show 1-x∈Ioi (0:ℝ) from sub_pos.mpr X.2) (by linarith)
  have J := (div_lt_iff_of_neg (log_neg' Q)).mpr (by simpa using H : 1*log (1-q)<log (1-x))
  exact div_neg_of_neg_of_pos (sub_neg.mpr J) (sq_pos_of_pos X.1)

theorem R_strict {q x : ℝ} (Q : q∈Ioo (0:ℝ) 1) (X : x∈Ioo (0:ℝ) 1) (J : x≠q) :
    0<R q x := by
  rcases lt_or_gt_of_ne J with L|L
  · obtain ⟨t,T,E⟩ := exists_deriv_eq_slope (R q) L
      (fun v V=>(R_deriv Q ⟨X.1.trans_le V.1,V.2.trans_lt Q.2⟩).continuousAt.continuousWithinAt)
      (fun v V=>(R_deriv Q ⟨X.1.trans V.1,V.2.trans Q.2⟩).differentiableAt.differentiableWithinAt)
    have TT : t∈Ioo (0:ℝ) 1 := ⟨X.1.trans T.1,T.2.trans Q.2⟩
    rw [(R_deriv Q TT).deriv,(contact Q).1,zero_sub] at E
    have H := (eq_div_iff (sub_pos.mpr L).ne').mp E
    linarith only [H,mul_neg_of_neg_of_pos (R1_neg Q TT T.2) (sub_pos.mpr L)]
  · obtain ⟨t,T,E⟩ := exists_deriv_eq_slope (R q) L
      (fun v V=>(R_deriv Q ⟨Q.1.trans_le V.1,V.2.trans_lt X.2⟩).continuousAt.continuousWithinAt)
      (fun v V=>(R_deriv Q ⟨Q.1.trans V.1,V.2.trans X.2⟩).differentiableAt.differentiableWithinAt)
    have TT : t∈Ioo (0:ℝ) 1 := ⟨Q.1.trans T.1,T.2.trans X.2⟩
    rw [(R_deriv Q TT).deriv,(contact Q).1,sub_zero] at E
    have H := (eq_div_iff (sub_pos.mpr L).ne').mp E
    exact H ▸ mul_pos (R1_pos Q TT T.1) (sub_pos.mpr L)

end FranklV22YZB23K6Reciprocal
#print axioms FranklV22YZB23K6Reciprocal.R_strict
#print axioms FranklV22YZB23K6Reciprocal.R1_deriv
