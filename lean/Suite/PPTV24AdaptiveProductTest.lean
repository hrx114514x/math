import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {Ω S : Type} [Fintype Ω]

def adaptiveAccept (K : S→Ω→ℝ) (next : S→Ω→S) (z : Ω→ℝ) (T : ℝ) :
    ℕ→S→ℝ→ℝ
  | 0,_,x => if T≤x then 1 else 0
  | n+1,s,x => ∑ u,K s u*adaptiveAccept K next z T n (next s u) (x+z u)

theorem exp_chord_unit (s z : ℝ) (z0 : 0≤z) (z1 : z≤1) :
    Real.exp (s*z)≤1+z*(Real.exp s-1) := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ s)
    (sub_nonneg.mpr z1) z0 (show (1-z)+z=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
  convert h using 1 <;> ring

theorem tiny_exp_bound_quad (s : ℝ) (s0 : 0≤s) (s1 : s≤1) : Real.exp s≤1+s+s^2 := by
  have norm : ‖(s:ℂ)‖≤1 := by rw [Complex.norm_real,Real.norm_of_nonneg s0]; exact s1
  have p := Complex.exp_bound_sq (0:ℂ) (s:ℂ) norm
  simp only [zero_add,Complex.exp_zero,smul_eq_mul,mul_one,norm_one,one_mul] at p
  rw [←Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg s0,Real.norm_eq_abs] at p
  exact (by linarith [(abs_le.mp p).2])

theorem adaptive_accept_mgf_bound (K : S→Ω→ℝ) (next : S→Ω→S) (z : Ω→ℝ)
    (K0 : ∀ s j,0≤K s j) (w : ℝ) (w0 : 0≤w) (M : ℝ) (m0 : 0≤M)
    (mg : ∀ s,∑ j,K s j*Real.exp (w*z j)≤M)
    (n : ℕ) (s : S) (T x : ℝ) :
    adaptiveAccept K next z T n s x ≤ Real.exp (w*(x-T))*M^n := by
  induction n generalizing s x with
  | zero =>
    simp only [adaptiveAccept,pow_zero,mul_one]
    split
    · exact Real.one_le_exp_iff.mpr (mul_nonneg w0 (sub_nonneg.mpr (by assumption)))
    · exact (Real.exp_pos _).le
  | succ n ih =>
    unfold adaptiveAccept
    calc
      _ ≤ ∑ j,K s j*(Real.exp (w*(x+z j-T))*M^n) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih (next s j) _ ) (K0 s j))
      _ = (Real.exp (w*(x-T))*M^n)*(∑ j,K s j*Real.exp (w*z j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [show w*(x+z j-T)=w*(x-T)+w*z j by ring,Real.exp_add]
        ring
      _ ≤ (Real.exp (w*(x-T))*M^n)*M := mul_le_mul_of_nonneg_left (mg s) (by positivity)
      _ = _ := by rw [pow_succ,mul_assoc]

theorem adaptive_bounded_score_exponential (K : S→Ω→ℝ) (next : S→Ω→S) (z : Ω→ℝ)
    (K0 : ∀ s j,0≤K s j) (K1 : ∀ s,∑ j,K s j=1)
    (z0 : ∀ j,0≤z j) (z1 : ∀ j,z j≤1)
    (q θ : ℝ) (q0 : 0≤q) (qθ : q<θ) (θ1 : θ≤1)
    (means : ∀ s,∑ j,K s j*z j≤q) :
    ∃ ρ : ℝ, 0≤ρ ∧ ρ<1 ∧ ∀ (n : ℕ) (s : S),adaptiveAccept K next z (θ*(n:ℝ)) n s 0≤ρ^n := by
  let w := (θ-q)/2
  let M := 1+q*(Real.exp w-1)
  let ρ := Real.exp (-(w*θ))*M
  have wp : 0<w := by dsimp [w]; linarith
  have w1 : w≤1 := by dsimp [w]; linarith
  have ex : 1≤Real.exp w := Real.one_le_exp_iff.mpr wp.le
  have M0 : 0≤M := add_nonneg (by norm_num) (mul_nonneg q0 (sub_nonneg.mpr ex))
  have mon (s : S) : (∑ j,K s j*Real.exp (w*z j))≤M := by
    calc
      _ ≤ ∑ j,K s j*(1+z j*(Real.exp w-1)) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (exp_chord_unit w (z j) (z0 j) (z1 j)) (K0 s j))
      _ = 1+(Real.exp w-1)*(∑ j,K s j*z j) := by
        simp only [mul_add,mul_one,Finset.sum_add_distrib,K1,←mul_assoc,←Finset.sum_mul]
        ring
      _ ≤ _ := by simpa [M,mul_comm] using add_le_add_left (mul_le_mul_of_nonneg_left (means s) (sub_nonneg.mpr ex)) 1
  have Mlt : M < Real.exp (w*θ) := by
    have e := tiny_exp_bound_quad w wp.le w1
    have u : q*w^2≤w^2 := by nlinarith [mul_nonneg (show 0≤1-q by linarith) (sq_nonneg w)]
    have ww : w+w=(θ-q) := by dsimp [w]; ring
    have st : 0<w^2 := sq_pos_of_pos wp
    have aux : w*θ=q*w+2*w^2 := by linarith [congrArg (fun x : ℝ => x*w) ww]
    calc
      _ ≤ 1+q*(w+w^2) := by dsimp [M]; nlinarith [mul_le_mul_of_nonneg_left e q0]
      _ < w*θ+1 := by nlinarith [u,aux,st]
      _ ≤ _ := Real.add_one_le_exp _
  have lt1 : ρ<1 := by
    have z := mul_lt_mul_of_pos_left Mlt (Real.exp_pos (-(w*θ)))
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at z
    exact z
  refine ⟨ρ,mul_nonneg (Real.exp_nonneg _) M0,lt1,fun n s => ?_⟩
  have bound := adaptive_accept_mgf_bound K next z K0 w wp.le M M0 mon n s (θ*(n:ℝ)) 0
  convert bound using 1
  unfold ρ
  rw [mul_pow,←Real.exp_nat_mul]
  congr 2
  ring

theorem adaptive_score_arbitrarily_small_error (K : S→Ω→ℝ) (next : S→Ω→S) (z : Ω→ℝ)
    (K0 : ∀ s j,0≤K s j) (K1 : ∀ s,∑ j,K s j=1)
    (z0 : ∀ j,0≤z j) (z1 : ∀ j,z j≤1) (q θ η : ℝ)
    (q0 : 0≤q) (qθ : q<θ) (θ1 : θ≤1) (η0 : 0<η)
    (means : ∀ s,∑ j,K s j*z j≤q) :
    ∃ N : ℕ, ∀ n : ℕ,n≥N → ∀ s : S,adaptiveAccept K next z (θ*(n:ℝ)) n s 0<η := by
  obtain ⟨ρ,r0,r1,h⟩ := adaptive_bounded_score_exponential K next z K0 K1 z0 z1 q θ q0 qθ θ1 means
  have ev := (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).eventually_lt_const η0
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ev
  exact ⟨N,fun n nn s => (h n s).trans_lt (hN n nn)⟩

#print axioms adaptive_score_arbitrarily_small_error
end
end LeanSuite.PPTSlot
