import Suite.FranklV22YZActualSharpConditional

namespace FranklV22YZExteriorS4
open Real Finset FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZActualSharpConditional (conditionalKL conditionalKL_chain)
open scoped BigOperators

def leftChoice (a : Bool) : AB→Bool := if a then F else U
def rightChoice (a : Bool) : AB→Bool := if a then S else U

noncomputable def obsKL {B : Type*} [Fintype B] [DecidableEq B]
    (f : AB→B) (p q : AB→ℝ) := KL (push f p) (push f q)

noncomputable def entropyChoice (p : AB→ℝ) (a b : Bool) :=
  (H (push (leftChoice a) p)-H (push J₂ p)+H (push S p))+
    (H (push (rightChoice b) p)-H (push J₁ p)+H (push F p))

/-- Literal conditional reference ratios in S4 (5). Branch true is B. -/
noncomputable def s4LogChoice (q : AB→ℝ) (a b : Bool) (z : AB) :=
  log ((push J₂ q (J₂ z)/push S q (S z))/push (leftChoice a) q (leftChoice a z)) +
    log ((push J₁ q (J₁ z)/push F q (F z))/push (rightChoice b) q (rightChoice b z))

noncomputable def s4Remainder (p q : AB→ℝ) (a b : Bool) :=
  2*conditionalKL U p q+
    (if a then obsKL U p q-obsKL F p q else 0)+
    (if b then obsKL U p q-obsKL S p q else 0)

private theorem push_witness {B : Type*} [Fintype B] [DecidableEq B] (f : AB→B)
    (q : AB→ℝ) (q0 : ∀ z,0≤q z) (z : AB) (Z : 0<q z) : 0<push f q (f z) := by
  unfold push
  exact Z.trans_le (single_le_sum (fun i _=>q0 i) (by simp))

private theorem supported_log_ratio_expectation {B C D : Type*}
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (p q : AB→ℝ) (p0 : ∀ z,0≤p z) (q0 : ∀ z,0≤q z) (sup : ∀ z,0<p z→0<q z)
    (m : AB→B) (j : AB→C) (v : AB→D) :
    E p (fun z=>log ((push j q (j z)/push m q (m z))/push v q (v z))) =
      H (push v p)-H (push j p)+H (push m p)+
        obsKL v p q-obsKL j p q+obsKL m p q := by
  unfold obsKL
  rw [←entropy_choice_correction m j v p q _ (fun _=>rfl)]
  unfold E
  apply sum_congr rfl
  intro z _
  rcases eq_or_lt_of_le (p0 z) with Z|Z
  · simp [←Z]
  · have M := push_witness m q q0 z (sup z Z)
    have J := push_witness j q q0 z (sup z Z)
    have V := push_witness v q q0 z (sup z Z)
    dsimp only
    rw [log_div (div_pos J M).ne' V.ne', log_div J.ne' M.ne']

/-- S4 (5) exactly for any genuinely supported finite binary pair law. -/
theorem actual_s4_endpoint_identity (p q : AB→ℝ) (p0 : ∀ z,0≤p z) (q0 : ∀ z,0≤q z)
    (sup : ∀ z,0<p z→0<q z) (a b : Bool) :
    entropyChoice p a b+rawR p q=E p (s4LogChoice q a b)+s4Remainder p q a b := by
  have A := supported_log_ratio_expectation p q p0 q0 sup S J₂ (leftChoice a)
  have B := supported_log_ratio_expectation p q p0 q0 sup F J₁ (rightChoice b)
  have D : E p (s4LogChoice q a b)=
      E p (fun z=>log ((push J₂ q (J₂ z)/push S q (S z))/push (leftChoice a) q (leftChoice a z)))+
      E p (fun z=>log ((push J₁ q (J₁ z)/push F q (F z))/push (rightChoice b) q (rightChoice b z))) := by
    unfold E s4LogChoice
    simp_rw [mul_add]
    rw [sum_add_distrib]
  rw [D,A,B]
  unfold entropyChoice rawR s4Remainder
  rw [conditionalKL_chain U p q p0 q0 sup]
  cases a <;> cases b <;> simp [leftChoice,rightChoice,obsKL] <;> ring

/-- S4 (6) gives the exact nonnegative KL remainder in every branch. -/
theorem actual_s4_remainder_cases (p q : AB→ℝ) (p0 : ∀ z,0≤p z) (q0 : ∀ z,0≤q z)
    (sup : ∀ z,0<p z→0<q z) :
    s4Remainder p q false false=2*conditionalKL U p q ∧
    s4Remainder p q true false=conditionalKL U p q+conditionalKL F p q ∧
    s4Remainder p q false true=conditionalKL U p q+conditionalKL S p q ∧
    s4Remainder p q true true=conditionalKL F p q+conditionalKL S p q := by
  simp only [s4Remainder,Bool.false_eq_true,if_false,if_true,add_zero]
  rw [conditionalKL_chain U p q p0 q0 sup,conditionalKL_chain F p q p0 q0 sup,
    conditionalKL_chain S p q p0 q0 sup]
  unfold obsKL
  constructor
  · trivial
  constructor <;> [ring; constructor <;> ring]

theorem actual_s4_remainder_nonnegative (p q : AB→ℝ) (p0 : ∀ z,0≤p z) (q0 : ∀ z,0≤q z)
    (sup : ∀ z,0<p z→0<q z) (a b : Bool) : 0≤s4Remainder p q a b := by
  have C (f : AB→Bool) : 0≤conditionalKL f p q := by
    rw [conditionalKL_chain f p q p0 q0 sup]
    exact sub_nonneg.mpr (push_kl f p q p0 sup q0)
  obtain ⟨AA,BA,AB',BB⟩ := actual_s4_remainder_cases p q p0 q0 sup
  cases a <;> cases b
  · rw [AA]; exact mul_nonneg (by norm_num) (C U)
  · rw [AB']; exact add_nonneg (C U) (C S)
  · rw [BA]; exact add_nonneg (C U) (C F)
  · rw [BB]; exact add_nonneg (C F) (C S)

theorem actual_s4_entropy_minimizer (p : AB→ℝ) :
    ∃ a b,entropyChoice p a b=rawPsi p := by
  classical
  let a := decide (H (push F p)≤H (push U p))
  let b := decide (H (push S p)≤H (push U p))
  refine ⟨a,b,?_⟩
  unfold entropyChoice rawPsi leftChoice rightChoice a b
  by_cases A : H (push F p)≤H (push U p) <;>
    by_cases B : H (push S p)≤H (push U p) <;>
    simp [A,B,min_eq_right,min_eq_left,le_of_not_ge]

theorem actual_s4_old_share_choice (p q : AB→ℝ) (p0 : ∀ z,0≤p z) (q0 : ∀ z,0≤q z)
    (sup : ∀ z,0<p z→0<q z) :
    ∃ a b,E p (s4LogChoice q a b)≤rawPsi p+rawR p q := by
  obtain ⟨a,b,H⟩ := actual_s4_entropy_minimizer p
  refine ⟨a,b,?_⟩
  have E := actual_s4_endpoint_identity p q p0 q0 sup a b
  rw [H] at E
  linarith only [E,actual_s4_remainder_nonnegative p q p0 q0 sup a b]

end FranklV22YZExteriorS4
#print axioms FranklV22YZExteriorS4.actual_s4_endpoint_identity
#print axioms FranklV22YZExteriorS4.actual_s4_remainder_cases
#print axioms FranklV22YZExteriorS4.actual_s4_remainder_nonnegative
#print axioms FranklV22YZExteriorS4.actual_s4_old_share_choice

