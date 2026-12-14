import Suite.FranklV22YZExteriorS4IStarLikelihoodArm

namespace FranklV22YZExteriorS4IStar
open Finset Real FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open scoped BigOperators

noncomputable def likelihoodSideScore (p q : AB→ℝ) (l : Bool) (c : ℝ) :=
  let W := literalArmLogShift q l
  max 0 (max
    (E p (likelihoodArmLog q l false)-c*max 0 (log (Z q (fun z=>W z/c))))
    (E p (likelihoodArmLog q l true)-c*max 0 (log (Z q (fun z=> -W z/c)))))

noncomputable def likelihoodSharp (q : AB→ℝ) (c : ℝ) :=
  ∑ l : Bool,likelihoodSideScore q q l c

theorem actual_S4_likelihood_score_mixture {I : Type*} [Fintype I]
    (q : AB→ℝ) (w : I→ℝ) (p : I→AB→ℝ) (c : ℝ)
    (w0 : ∀ i,0≤w i) (w1 : ∑ i,w i=1)
    (p0 : ∀ i z,0≤p i z) (p1 : ∀ i,∑ z,p i z=1)
    (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1) (C0 : 0<c)
    (mean : ∀ z,∑ i,w i*p i z=q z) :
    likelihoodSharp q c≤∑ i,w i*(rawPsi (p i)+2*(1+c)*KL (p i) q) := by
  have linear (f : AB→ℝ) (d : ℝ) :
      E q f-d=∑ i,w i*(E (p i) f-d) := by
    unfold E
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul,w1,one_mul]
    congr 1
    simp_rw [mul_sum,←mul_assoc]
    rw [sum_comm]
    simp_rw [←sum_mul,mean]
  have A (l : Bool) : likelihoodSideScore q q l c≤∑ i,w i*likelihoodSideScore (p i) q l c := by
    unfold likelihoodSideScore
    dsimp only
    rw [linear,linear]
    apply max_le
    · exact sum_nonneg (fun i _=>mul_nonneg (w0 i) (le_max_left _ _))
    · apply max_le
      · exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left
          ((le_max_left _ _).trans (le_max_right _ _)) (w0 i))
      · exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left
          ((le_max_right _ _).trans (le_max_right _ _)) (w0 i))
  unfold likelihoodSharp
  calc
    _ ≤ ∑ l : Bool,∑ i,w i*likelihoodSideScore (p i) q l c := sum_le_sum (fun l _=>A l)
    _ = ∑ i,w i*(∑ l : Bool,likelihoodSideScore (p i) q l c) := by rw [sum_comm]; simp_rw [←mul_sum]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rcases eq_or_lt_of_le (w0 i) with Z|Z
      · simp [←Z]
      · apply mul_le_mul_of_nonneg_left _ Z.le
        have S (z : AB) (P : 0<p i z) : 0<q z := by
          have H₀ := single_le_sum (s:=univ) (f:=fun j=>w j*p j z)
            (fun j _=>mul_nonneg (w0 j) (p0 j z)) (mem_univ i)
          rw [mean z] at H₀
          exact (mul_pos Z P).trans_le H₀
        have D := sum_le_sum (s:=univ) (fun l (_ : l ∈ (univ : Finset Bool))=>
          actual_S4_literal_likelihood_score_envelope (p i) q (p0 i) (p1 i) q0 q1 S l c C0)
        change (∑ l : Bool,likelihoodSideScore (p i) q l c)≤_ at D
        apply D.trans_eq
        simp only [Fintype.sum_bool,armResidual,rawPsi,armSelf,armOther,armUnionOther,
          Bool.false_eq_true,if_false,if_true]
        ring

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_S4_likelihood_score_mixture
