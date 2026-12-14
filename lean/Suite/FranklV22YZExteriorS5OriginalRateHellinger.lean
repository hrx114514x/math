import Suite.FranklV22YZLateS30RawPayments
import Suite.FranklV22YZExteriorS5ActualOrientationMoments

namespace FranklV22YZExteriorS5OriginalRateHellinger
open Real Finset
open FranklV22YZLateS30RawPayments (finiteKL)
open scoped BigOperators
variable {I : Type*} [Fintype I]

private theorem rate_hellinger_atom {p q : ℝ} (P : 0≤p) (Q : 0≤q)
    (S : 0<p→0<q) : 2*(p-√p*√q)≤p*(log p-log q) := by
  rcases eq_or_lt_of_le P with Z | PP
  · simp [←Z]
  · have QQ := S PP
    let a := √p
    let b := √q
    have A : 0<a := sqrt_pos.mpr PP
    have B : 0<b := sqrt_pos.mpr QQ
    have C := log_le_sub_one_of_pos (div_pos B A)
    rw [log_div B.ne' A.ne'] at C
    have EP : log p=2*log a := by
      have H : a^2=p := sq_sqrt P
      rw [←H,log_pow]
      norm_num
    have EQ : log q=2*log b := by
      have H : b^2=q := sq_sqrt Q
      rw [←H,log_pow]
      norm_num
    have H := mul_le_mul_of_nonneg_left C (show 0≤2*p by positivity)
    have U : 2*p*(b/a-1)=2*(a*b-p) := by
      field_simp [A.ne']
      have K : a^2=p := sq_sqrt P
      nlinarith only [K,
        congrArg (fun x=>x*b) K]
    rw [U] at H
    change 2*(p-a*b)≤p*(log p-log q)
    rw [EP,EQ]
    linarith only [H]

/-- Square-root probability gap bounded by the original finite conditional
KL, including any posterior zeros and every matched support endpoint. -/
theorem original_finite_KL_controls_square_roots (p q : I→ℝ)
    (P : ∀ i,0≤p i) (Q : ∀ i,0≤q i)
    (P1 : ∑ i,p i=1) (Q1 : ∑ i,q i=1)
    (Abs : ∀ i,0<p i→0<q i) :
    (∑ i,(√(p i)-√(q i))^2)≤finiteKL p q := by
  have A (i : I) : (√(p i)-√(q i))^2 =
      (q i-p i)+2*(p i-√(p i)*√(q i)) := by
    nlinarith only [sq_sqrt (P i),sq_sqrt (Q i)]
  simp_rw [A,sum_add_distrib,sum_sub_distrib,Q1,P1,sub_self,zero_add]
  exact sum_le_sum (fun i _=>rate_hellinger_atom (P i) (Q i) (Abs i))

theorem original_geom_linearized_loss
    {a b x y M : ℝ} (A : 0<a) (B : 0<b) (M0 : b/a≤M) (M1 : a/b≤M) :
    a*b-x*y+(b/(2*a))*(x^2-a^2)+(a/(2*b))*(y^2-b^2) ≤
      M*((x-a)^2+(y-b)^2) := by
  have E : a*b-x*y+(b/(2*a))*(x^2-a^2)+(a/(2*b))*(y^2-b^2) ≤
      (b/a)*(x-a)^2+(a/b)*(y-b)^2 := by
    have BT : 0<2*a*b := by positivity
    apply (mul_le_mul_left BT).mp
    have T := sq_nonneg (b*(x-a)+a*(y-b))
    have Cb : (2*a*b)*(b/(2*a))=b^2 := by
      rw [←mul_div_assoc]
      field_simp [A.ne'] <;> ring
    have Ca : (2*a*b)*(a/(2*b))=a^2 := by
      rw [←mul_div_assoc]
      field_simp [B.ne'] <;> ring
    have Db : (2*a*b)*(b/a)=2*b^2 := by
      rw [←mul_div_assoc]
      field_simp [A.ne'] <;> ring
    have Da : (2*a*b)*(a/b)=2*a^2 := by
      rw [←mul_div_assoc]
      field_simp [B.ne'] <;> ring
    calc
      _ = (2*a*b)*(a*b-x*y)+b^2*(x^2-a^2)+a^2*(y^2-b^2) := by
        simp only [mul_add,←mul_assoc,Cb,Ca]
      _ ≤ (2*b^2)*(x-a)^2+(2*a^2)*(y-b)^2 := by nlinarith only [T]
      _ = _ := by simp only [mul_add,←mul_assoc,Db,Da]

  calc
    _ ≤ _ := E
    _ ≤ M*(x-a)^2+M*(y-b)^2 := add_le_add
      (mul_le_mul_of_nonneg_right M0 (sq_nonneg _)) (mul_le_mul_of_nonneg_right M1 (sq_nonneg _))
    _ = _ := by ring

end FranklV22YZExteriorS5OriginalRateHellinger
#print axioms FranklV22YZExteriorS5OriginalRateHellinger.original_finite_KL_controls_square_roots
#print axioms FranklV22YZExteriorS5OriginalRateHellinger.original_geom_linearized_loss
