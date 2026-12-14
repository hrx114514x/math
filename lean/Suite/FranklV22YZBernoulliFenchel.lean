import Suite.FranklV22YZEarlyOrientationVariational

namespace FranklV22YZBernoulliFenchel
open Real Set
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZEarlyOrientationVariational (KL_nonneg_exact)

noncomputable def Z (q t : ℝ) := 1-q+q*exp t
noncomputable def posterior (q t : ℝ) := q*exp t/Z q t

theorem z_pos {q : ℝ} (Q : q∈Ioo (0:ℝ) 1) (t : ℝ) : 0<Z q t :=
  add_pos (sub_pos.mpr Q.2) (mul_pos Q.1 (exp_pos t))

theorem poster_not {q : ℝ} (Q : q∈Ioo (0:ℝ) 1) (t : ℝ) :
    1-posterior q t=(1-q)/Z q t := by
  unfold posterior
  field_simp [(z_pos Q t).ne']
  unfold Z
  ring

theorem post_inside {q : ℝ} (Q : q∈Ioo (0:ℝ) 1) (t : ℝ) :
    posterior q t∈Ioo (0:ℝ) 1 := by
  refine ⟨div_pos (mul_pos Q.1 (exp_pos t)) (z_pos Q t),?_⟩
  apply sub_pos.mp
  rw [poster_not Q t]
  exact div_pos (sub_pos.mpr Q.2) (z_pos Q t)

theorem exact_information_tilt (p q t : ℝ) (Q : q∈Ioo (0:ℝ) 1) :
    KL p (posterior q t)=KL p q-p*t+log (Z q t) := by
  have A : log (posterior q t)=log q+t-log (Z q t) := by
    unfold posterior
    rw [log_div (mul_pos Q.1 (exp_pos t)).ne' (z_pos Q t).ne',
      log_mul Q.1.ne' (exp_pos t).ne',log_exp]
  have B : log (1-posterior q t)=log (1-q)-log (Z q t) := by
    rw [poster_not Q t,log_div (sub_pos.mpr Q.2).ne' (z_pos Q t).ne']
  unfold KL
  rw [A,B]
  ring

theorem bernoulli_Fenchel (p q t : ℝ) (P : p∈Icc (0:ℝ) 1) (Q : q∈Ioo (0:ℝ) 1) :
    p*t-KL p q≤log (Z q t) := by
  have H := KL_nonneg_exact (post_inside Q t) P
  rw [exact_information_tilt p q t Q] at H
  linarith

theorem actual_Fenchel_interior_contact (p q : ℝ) (P : p∈Ioo (0:ℝ) 1) (Q : q∈Ioo (0:ℝ) 1) :
    ∃ t, p*t-KL p q=log (Z q t) := by
  let t := log (p*(1-q)/(q*(1-p)))
  have E : exp t=p*(1-q)/(q*(1-p)) :=
    exp_log (div_pos (mul_pos P.1 (sub_pos.mpr Q.2)) (mul_pos Q.1 (sub_pos.mpr P.2)))
  have H : posterior q t=p := by
    unfold posterior Z
    rw [E]
    have B : 1-q+q*(p*(1-q)/(q*(1-p)))=(1-q)/(1-p) := by
      field_simp [Q.1.ne',(sub_pos.mpr P.2).ne']
      ring
    rw [B]
    field_simp [Q.1.ne',(sub_pos.mpr P.2).ne',(sub_pos.mpr Q.2).ne'] <;> ring
  have I := exact_information_tilt p q t Q
  rw [H,show KL p p=0 by simp [KL]] at I
  exact ⟨t,by linarith⟩

end FranklV22YZBernoulliFenchel
#print axioms FranklV22YZBernoulliFenchel.actual_Fenchel_interior_contact
