import Suite.PPTV24ProbeMarginalScore
namespace LeanSuite.PPTSlot
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
def trialTower (A : Type) : ℕ→Type
  | 0 => Unit
  | n+1 => A × trialTower A n

instance trialTower_fintype (A : Type) [Fintype A] (n : ℕ) : Fintype (trialTower A n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n h =>
    letI := h
    exact inferInstanceAs (Fintype (A × trialTower A n))

instance trialTower_decEq (A : Type) [DecidableEq A] (n : ℕ) : DecidableEq (trialTower A n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n h =>
    letI := h
    exact inferInstanceAs (DecidableEq (A × trialTower A n))

instance trialTower_nonempty (A : Type) [Nonempty A] (n : ℕ) : Nonempty (trialTower A n) := by
  induction n with
  | zero => exact inferInstanceAs (Nonempty Unit)
  | succ n h =>
    letI := h
    exact inferInstanceAs (Nonempty (A × trialTower A n))

variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
local notation "P" => probeOutcome A × probeOutcome B
abbrev trialMatrix (A B : Type) (n : ℕ) := Matrix (trialTower A n × trialTower B n) (trialTower A n × trialTower B n) ℂ

def actualProbeAccept (z : P→ℝ) (T : ℝ) : (n : ℕ) → trialMatrix A B n → ℝ → ℝ
  | 0, X, x => if T≤x then X.trace.re else 0
  | n+1, X, x => ∑ i : P, actualProbeAccept z T n
      (measureRest (localProbeEffect i.1) (localProbeEffect i.2) X) (x+z i)

theorem actual_adversary_accept_mgf (z : P→ℝ) (q s : ℝ) (s0 : 0≤s) (q0 : 0≤q)
    (hz : ∀ i,0≤z i ∧ z i≤1)
    (hs : ∀ Y ∈ normalizedProductSep A B, (∑ i,probeLawLinear Y i*z i)≤q)
    (T : ℝ) (n : ℕ) (X : trialMatrix A B n) (hx : productSeparable X) (x : ℝ) :
    actualProbeAccept z T n X x ≤
      Real.exp (s*(x-T))*(1+q*(Real.exp s-1))^n*X.trace.re := by
  let M := 1+q*(Real.exp s-1)
  have M0 : 0≤M := by
    dsimp [M]
    exact add_nonneg zero_le_one (mul_nonneg q0 (sub_nonneg.mpr (Real.one_le_exp_iff.mpr s0)))
  induction n generalizing x with
  | zero =>
    have t0 : 0≤X.trace.re := by
      by_cases eq : X=0
      · simp [eq]
      exact (psd_trace_pos_of_nonzero X (probe_local_nonnegative X hx) eq).le
    rw [actualProbeAccept, pow_zero,mul_one]
    split_ifs with ht
    · exact le_mul_of_one_le_left t0 (Real.one_le_exp_iff.mpr (mul_nonneg s0 (sub_nonneg.mpr ht)))
    · exact mul_nonneg (Real.exp_nonneg _) t0
  | succ n ih =>
    rw [actualProbeAccept]
    change _ ≤ Real.exp (s*(x-T))*M^(n+1)*X.trace.re
    calc
      _ ≤ ∑ i : P, Real.exp (s*(x+z i-T))*M^n*
        (measureRest (localProbeEffect i.1) (localProbeEffect i.2) X).trace.re := by
        apply Finset.sum_le_sum
        intro i _
        exact ih _ (local_conditioning_preserves_separable _ _ (localProbeEffect_PSD i.1)
          (localProbeEffect_PSD i.2) X hx) _
      _ = (Real.exp (s*(x-T))*M^n) * ∑ i : P,
          (measureRest (localProbeEffect i.1) (localProbeEffect i.2) X).trace.re*Real.exp (s*z i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [show s*(x+z i-T)=s*(x-T)+s*z i by ring,Real.exp_add]
        ring
      _ ≤ (Real.exp (s*(x-T))*M^n)*(X.trace.re*M) :=
        mul_le_mul_of_nonneg_left (actual_conditional_probe_mgf X hx z q s s0 hz hs)
          (mul_nonneg (Real.exp_nonneg _) (pow_nonneg M0 _))
      _ = _ := by rw [pow_succ]; ring


theorem scalar_probe_rate (q θ : ℝ) (q0 : 0≤q) (qθ : q<θ) (θ1 : θ≤1) :
    ∃ s : ℝ, 0≤s ∧ 0≤Real.exp (-(s*θ))*(1+q*(Real.exp s-1)) ∧
      Real.exp (-(s*θ))*(1+q*(Real.exp s-1))<1 := by
  let w := (θ-q)/2
  let M := 1+q*(Real.exp w-1)
  have wp : 0<w := by dsimp [w]; linarith
  have w1 : w≤1 := by dsimp [w]; linarith
  have ex : 1≤Real.exp w := Real.one_le_exp_iff.mpr wp.le
  have M0 : 0≤M := add_nonneg (by norm_num) (mul_nonneg q0 (sub_nonneg.mpr ex))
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
  refine ⟨w,wp.le,mul_nonneg (Real.exp_nonneg _) M0,?_⟩
  have v := mul_lt_mul_of_pos_left Mlt (Real.exp_pos (-(w*θ)))
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at v
  exact v

theorem actual_adversary_exponential (z : P→ℝ) (q θ : ℝ) (q0 : 0≤q)
    (qθ : q<θ) (θ1 : θ≤1) (hz : ∀ i,0≤z i ∧ z i≤1)
    (hs : ∀ Y ∈ normalizedProductSep A B, (∑ i,probeLawLinear Y i*z i)≤q) :
    ∃ ρ : ℝ, 0≤ρ ∧ ρ<1 ∧ ∀ (n : ℕ) (X : trialMatrix A B n), productSeparable X →
      X.trace.re=1 → actualProbeAccept z (θ*n) n X 0≤ρ^n := by
  obtain ⟨s,s0,r0,r1⟩ := scalar_probe_rate q θ q0 qθ θ1
  refine ⟨_,r0,r1,?_⟩
  intro n X hx tx
  have h := actual_adversary_accept_mgf z q s s0 q0 hz hs (θ*n) n X hx 0
  rw [tx,mul_one] at h
  convert h using 1
  rw [mul_pow,←Real.exp_nat_mul]
  congr 2
  ring

#print axioms actual_adversary_exponential
end
end LeanSuite.PPTSlot
