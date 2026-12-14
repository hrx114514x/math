import Suite.FranklV22YZExteriorS4IStarLikelihood

namespace FranklV22YZExteriorS4IStar
open Real Set Finset FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open scoped BigOperators

def armSelf (l : Bool) : AB→Bool := if l then S else F
def armOther (l : Bool) : AB→Bool := if l then F else S
def armUnionOther (l : Bool) : AB→AB := if l then J₁ else J₂

noncomputable def armResidual (p : AB→ℝ) (l : Bool) :=
  min (H (push U p)) (H (push (armSelf l) p)) -
    H (push (armUnionOther l) p)+H (push (armOther l) p)

noncomputable def likelihoodArmLog (q : AB→ℝ) (l s : Bool) (z : AB) :=
  let o := armOther l
  let oT := armUnionOther l
  let f := if s then armSelf l else U
  log ((push oT q (oT z) / push o q (o z))/push f q (f z))

noncomputable def literalArmLogShift (q : AB→ℝ) (l : Bool) (z : AB) :=
  log (push (armSelf l) q (armSelf l z)/push U q (U z))

private theorem positive_push_support {B : Type*} [Fintype B] [DecidableEq B]
    (q : AB→ℝ) (q0 : ∀ z,0≤q z) (f : AB→B) (i : AB) (I : 0<q i) :
    0<push f q (f i) := by
  unfold push
  exact I.trans_le (single_le_sum (fun z _=>q0 z) (by simp))

theorem literalArmLogShift_eq_diff (q : AB→ℝ) (q0 : ∀ z,0≤q z) (l : Bool)
    (z : AB) (S0 : 0<q z) :
    literalArmLogShift q l z=likelihoodArmLog q l false z-likelihoodArmLog q l true z := by
  have A := positive_push_support q q0 (armSelf l) z S0
  have B := positive_push_support q q0 U z S0
  have C := positive_push_support q q0 (armOther l) z S0
  have D := positive_push_support q q0 (armUnionOther l) z S0
  unfold literalArmLogShift likelihoodArmLog
  simp only [if_false,if_true,Bool.false_eq_true]
  rw [log_div A.ne' B.ne',log_div (div_pos D C).ne' B.ne',log_div (div_pos D C).ne' A.ne']
  ring

private theorem arm_expectation_formula (p q : AB→ℝ) (p0 : ∀ z,0≤p z) (q0 : ∀ z,0≤q z)
    (sup : ∀ z,0<p z→0<q z) (l s : Bool) :
    let o := armOther l
    let oT := armUnionOther l
    let f := if s then armSelf l else U
    E p (likelihoodArmLog q l s) =
      H (push f p)-H (push oT p)+H (push o p)+
        KL (push f p) (push f q)-KL (push oT p) (push oT q)+KL (push o p) (push o q) := by
  dsimp only
  let o := armOther l
  let oT := armUnionOther l
  let f := if s then armSelf l else U
  change _ = H (push f p)-H (push oT p)+H (push o p)+
        KL (push f p) (push f q)-KL (push oT p) (push oT q)+KL (push o p) (push o q)
  rw [←entropy_choice_correction o oT f p q _ (fun _=>rfl)]
  unfold E
  apply sum_congr rfl
  intro z _
  rcases eq_or_lt_of_le (p0 z) with Z|Z
  · simp [←Z]
  · have A := positive_push_support q q0 f z (sup z Z)
    have B := positive_push_support q q0 o z (sup z Z)
    have C := positive_push_support q q0 oT z (sup z Z)
    change p z*log ((push oT q (oT z)/push o q (o z))/push f q (f z))=
      p z*(log (push oT q (oT z))-log (push o q (o z))-log (push f q (f z)))
    rw [log_div (div_pos C B).ne' A.ne',log_div C.ne' B.ne']

theorem actual_arm_residual_nonnegative (p : AB→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (l : Bool) :
    0≤armResidual p l := by
  have B := pair_entropy_bound p p0 p1
  change H p≤H (push F p)+H (push S p) at B
  have C := (entropy_push_le (armUnionOther l) p p0).trans B
  have D := pair_entropy_bound (push (armUnionOther l) p)
    (push_nonneg (armUnionOther l) p p0) ((push_total (armUnionOther l) p).trans p1)
  rw [push_comp,push_comp] at D
  have U' : Prod.fst ∘ armUnionOther l=U := by cases l <;> rfl
  have O' : Prod.snd ∘ armUnionOther l=armOther l := by cases l <;> rfl
  rw [U',O'] at D
  have P : H (push F p)+H (push S p)=H (push (armSelf l) p)+H (push (armOther l) p) := by
    cases l <;> simp [armSelf,armOther,add_comm]
  rw [P] at C
  have G : H (push (armUnionOther l) p)-H (push (armOther l) p)≤
      min (H (push U p)) (H (push (armSelf l) p)) :=
    le_min (by linarith only [D]) (by linarith only [C])
  unfold armResidual
  linarith only [G]

theorem actual_arm_endpoint_choice (p q : AB→ℝ) (p0 : ∀ z,0≤p z) (q0 : ∀ z,0≤q z)
    (sup : ∀ z,0<p z→0<q z) (l : Bool) :
    min (E p (likelihoodArmLog q l false)) (E p (likelihoodArmLog q l true))≤armResidual p l+KL p q := by
  have X := arm_expectation_formula p q p0 q0 sup l false
  have Y := arm_expectation_formula p q p0 q0 sup l true
  simp only [if_false,if_true,Bool.false_eq_true] at X Y
  have U' : Prod.fst ∘ armUnionOther l=U := by cases l <;> rfl
  have O' : Prod.snd ∘ armUnionOther l=armOther l := by cases l <;> rfl
  have A := push_coarser_kl (armUnionOther l) Prod.fst p q p0 q0 sup
  have B := push_coarser_kl (armUnionOther l) Prod.snd p q p0 q0 sup
  rw [U'] at A
  rw [O'] at B
  have C := push_kl (armOther l) p q p0 sup q0
  have D := push_kl (armSelf l) p q p0 sup q0
  unfold armResidual
  rcases le_total (H (push U p)) (H (push (armSelf l) p)) with Z|Z
  · rw [min_eq_left Z]
    exact (min_le_left _ _).trans (by linarith only [X,A,C])
  · rw [min_eq_right Z]
    exact (min_le_right _ _).trans (by linarith only [Y,B,D])

/-- Exact source 0c215edc3cb639ab branch score envelope, with the literal
Q marginal-ratio likelihood and true finite pair laws, also for boundary
references provided the actual P support is included in Q. -/
theorem actual_S4_literal_likelihood_score_envelope (p q : AB→ℝ)
    (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1)
    (sup : ∀ z,0<p z→0<q z) (l : Bool) (c : ℝ) (C0 : 0<c) :
    let W := literalArmLogShift q l
    max 0 (max
      (E p (likelihoodArmLog q l false)-c*max 0 (log (Z q (fun z=>W z/c))))
      (E p (likelihoodArmLog q l true)-c*max 0 (log (Z q (fun z=> -W z/c))))) ≤
      armResidual p l+(1+c)*KL p q := by
  dsimp only
  have A := actual_S4_likelihood_switch_charge p q (likelihoodArmLog q l false) (likelihoodArmLog q l true)
    p0 p1 q0 q1 sup c (armResidual p l) C0 (actual_arm_residual_nonnegative p p0 p1 l)
    (actual_arm_endpoint_choice p q p0 q0 sup l)
  dsimp only at A
  have Zp : Z q (fun z=>literalArmLogShift q l z/c)=
      Z q (fun z=>(likelihoodArmLog q l false z-likelihoodArmLog q l true z)/c) := by
    unfold Z
    apply sum_congr rfl
    intro z _
    rcases eq_or_lt_of_le (q0 z) with S0|S0
    · simp [←S0]
    · dsimp only
      rw [literalArmLogShift_eq_diff q q0 l z S0]
  have Zm : Z q (fun z=> -literalArmLogShift q l z/c)=
      Z q (fun z=> -(likelihoodArmLog q l false z-likelihoodArmLog q l true z)/c) := by
    unfold Z
    apply sum_congr rfl
    intro z _
    rcases eq_or_lt_of_le (q0 z) with S0|S0
    · simp [←S0]
    · dsimp only
      rw [literalArmLogShift_eq_diff q q0 l z S0]
  rw [Zp,Zm]
  exact A

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_S4_literal_likelihood_score_envelope
