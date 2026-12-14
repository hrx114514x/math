import Suite.FranklV22YZB23K6Moment
namespace FranklV22YZB23K6MomentTail
open Real Set
open FranklV22YZB23K6Moment (component2 b a2)
open FranklV22YZB23K6Reciprocal (a1)
open FranklV22YZB18LiteralIdentity (M)
def r : ℝ := 0.72

theorem majorant_step (n : ℕ) :
    (25+(n:ℝ))^2 * r^(2*(n+1)+44) ≤
      (0.6:ℝ)*((24+(n:ℝ))^2 * r^(2*n+44)) := by
  rw [show 2*(n+1)+44=(2*n+44)+2 by omega,pow_add]
  have N : 0≤(n:ℝ) := by positivity
  have T : (25+(n:ℝ))^2*r^2≤0.6*(24+(n:ℝ))^2 := by
    norm_num [r]
    nlinarith [sq_nonneg (n:ℝ)]
  convert mul_le_mul_of_nonneg_right T (pow_nonneg (by norm_num [r] : 0≤r) (2*n+44)) using 1 <;> ring

theorem geometric_majorant (n : ℕ) :
    (24+(n:ℝ))^2*r^(2*n+44) ≤ 24^2*r^44*(0.6:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have H := majorant_step n
    have J := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ)≤0.6)
    push_cast
    rw [pow_succ]
    convert H.trans J using 1 <;> ring

theorem tail_b {q : ℝ} (n : ℕ) :
    b q (n+23)=M/(((n:ℝ)+24)*((n:ℝ)+25)) := by
  have H : n+23≠0 := by omega
  have J : n+23≠1 := by omega
  simp [b,H,J,Nat.cast_add]
  ring_nf

theorem tail_moment_bound {q x : ℝ} (Q : q∈Icc (0:ℝ) r)
    (X : x∈Icc (0:ℝ) r) (A : |a2 x/a1 q|≤2) (n : ℕ) :
    |component2 (n+24) q x|≤2*(24+(n:ℝ))^2*r^(n+22) := by
  have H : n+24-1=n+23 := by omega
  have J : n+23-1=n+22 := by omega
  unfold component2
  rw [H,J]
  push_cast
  let a := (n:ℝ)+24
  let b := (n:ℝ)+23
  have P : 0≤a := by dsimp [a]; positivity
  have P' : 0≤b := by dsimp [b]; positivity
  have R : q^(n+23)≤r^(n+22) := by
    calc
      _ ≤ r^(n+23) := pow_le_pow_left₀ Q.1 Q.2 _
      _ = r^(n+22)*r := by rw [show n+23=(n+22)+1 by omega,pow_succ]
      _ ≤ r^(n+22) := mul_le_of_le_one_right (pow_nonneg (by norm_num [r]) _) (by norm_num [r])
  have X1 := pow_le_pow_left₀ X.1 X.2 (n+22)
  change |a*b*x^(n+22)-a*q^(n+23)*(a2 x/a1 q)|≤2*(24+(n:ℝ))^2*r^(n+22)
  calc
    _ ≤ |a*b*x^(n+22)|+|a*q^(n+23)*(a2 x/a1 q)| := abs_sub _ _
    _ = a*b*x^(n+22)+a*q^(n+23)*|a2 x/a1 q| := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg P P') (pow_nonneg X.1 _)),
        abs_mul,abs_of_nonneg (mul_nonneg P (pow_nonneg Q.1 _))]
    _ ≤ a*b*r^(n+22)+a*r^(n+22)*2 := by
      apply add_le_add (mul_le_mul_of_nonneg_left X1 (mul_nonneg P P'))
      exact mul_le_mul (mul_le_mul_of_nonneg_left R P) A (abs_nonneg _) (mul_nonneg P (pow_nonneg (by norm_num [r]) _))
    _ ≤ _ := by
      have E : a*b+a*2≤2*(24+(n:ℝ))^2 := by dsimp [a,b]; nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
      have F := mul_le_mul_of_nonneg_right E (pow_nonneg (by norm_num [r] : 0≤r) (n+22))
      linarith only [F,show (a*b+a*2)*r^(n+22)=a*b*r^(n+22)+a*r^(n+22)*2 by ring]

theorem tail_term {q x : ℝ} (Q : q∈Icc (0:ℝ) r)
    (X : x∈Icc (0:ℝ) r) (A : |a2 x/a1 q|≤2)
    (Mpos : 0≤M) (Mhi : M≤10) (n : ℕ) :
    b q (n+23)*(component2 (n+24) q x)^2 ≤
      40*(24:ℝ)^2*r^44*(0.6:ℝ)^n := by
  let j : ℝ := 24+(n:ℝ)
  let K := r^(n+22)
  have J : 0<j := by dsimp [j]; positivity
  have KP : 0≤K := pow_nonneg (by norm_num [r] : 0≤r) _
  have D : b q (n+23)≤10/(j^2) := by
    rw [tail_b]
    have H : j^2≤((n:ℝ)+24)*((n:ℝ)+25) := by
      dsimp [j]
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    exact (div_le_div_of_nonneg_right Mhi (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos J) H)
  have S := tail_moment_bound Q X A n
  have T : (component2 (n+24) q x)^2≤(2*j^2*K)^2 := by
    rw [←sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr S
  have V := geometric_majorant n
  calc
    _ ≤ (10/j^2)*(component2 (n+24) q x)^2 := mul_le_mul_of_nonneg_right D (sq_nonneg _)
    _ ≤ (10/j^2)*(2*j^2*K)^2 := mul_le_mul_of_nonneg_left T (by positivity)
    _ = 40*j^2*r^(2*n+44) := by
      have H : K^2=r^(2*n+44) := by dsimp [K]; rw [←pow_mul]; congr 1 <;> omega
      rw [←H]
      field_simp [J.ne']
      <;> ring
    _ ≤ _ := by nlinarith only [V]

theorem tail_below_one_twentieth {q x : ℝ} (Q : q∈Icc (0:ℝ) r)
    (X : x∈Icc (0:ℝ) r) (A : |a2 x/a1 q|≤2)
    (Mpos : 0≤M) (Mhi : M≤10) :
    Summable (fun n : ℕ => b q (n+23)*(component2 (n+24) q x)^2) ∧
      (∑' n : ℕ, b q (n+23)*(component2 (n+24) q x)^2) < 0.05 := by
  let F := fun n : ℕ=> b q (n+23)*(component2 (n+24) q x)^2
  let C : ℝ := 40*24^2*r^44
  have G := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤0.6) (by norm_num : (0.6:ℝ)<1)
  have HG := G.mul_left C
  have P (n : ℕ) : F n≤C*(0.6:ℝ)^n := tail_term Q X A Mpos Mhi n
  have HF : Summable F := Summable.of_nonneg_of_le
    (fun n=>by dsimp [F]; rw [tail_b]; positivity) P HG
  refine ⟨HF,(HF.tsum_le_tsum P HG).trans_lt ?_⟩
  rw [G.tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num [C,r]

end FranklV22YZB23K6MomentTail
#print axioms FranklV22YZB23K6MomentTail.tail_below_one_twentieth
#print axioms FranklV22YZB23K6MomentTail.geometric_majorant

