import Suite.RankV10ExplicitHomogenization
import Suite.RankV10HomogeneousBinaryRoot
import Suite.RankV10PointwiseSharedShift

namespace PPTRank
open scoped BigOperators
open MvPolynomial
set_option maxHeartbeats 1800000

private theorem homogeneous_eval_smul_affine_chart {σ : Type*} {f : MvPolynomial σ ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) (c : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (c • x) f = c^d * MvPolynomial.eval x f := by
  let L := (Polynomial.evalRingHom c).comp (Polynomial.mapRingHom (MvPolynomial.eval x))
  have hL : L.comp (scaleAllPolyVars σ ℂ) = MvPolynomial.eval (c • x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [L,scaleAllPolyVars,RingHom.comp_apply]
    · intro i
      simp [L,scaleAllPolyVars,RingHom.comp_apply,Pi.smul_apply,smul_eq_mul] <;> exact mul_comm _ _
  rw [← hL, RingHom.comp_apply, (isHomogeneous_iff_scale_all_variables _ _).mp hf]
  simp [L,RingHom.comp_apply] <;> exact mul_comm _ _

/-- Homogeneous components give a lift in the same graded ideal, not
merely an arbitrary homogeneous lift of the dehomogenization. -/
theorem graded_ideal_element_homogenizes_within_ideal {σ : Type*}
    (I : Ideal (MvPolynomial (Option σ) ℂ))
    (hI : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (p : MvPolynomial (Option σ) ℂ) (hp : p ∈ I)
    (D : ℕ) (hD : p.totalDegree ≤ D) :
    ∃ q, q ∈ I ∧ q.IsHomogeneous D ∧ dehomAtOne q = dehomAtOne p := by
  classical
  let q : MvPolynomial (Option σ) ℂ := ∑ d ∈ Finset.range (p.totalDegree+1),
    X none^(D-d) * homogeneousComponent d p
  have hx : dehomAtOne (X none : MvPolynomial (Option σ) ℂ) = 1 := by
    change MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim' 1 MvPolynomial.X) (X none) = _
    simp only [MvPolynomial.eval₂Hom_X']
    rfl
  refine ⟨q,?_,?_,?_⟩
  · apply Submodule.sum_mem
    intro d _
    exact I.mul_mem_left _ (hI p hp d)
  · apply IsHomogeneous.sum
    intro d hd
    have h := (isHomogeneous_X (R := ℂ) (none : Option σ)).pow (D-d)
    have h' := h.mul (homogeneousComponent_isHomogeneous d p)
    simpa [Nat.sub_add_cancel (show d ≤ D by
      have := Finset.mem_range.mp hd
      omega)] using h'
  · simp only [q,map_sum,map_mul,map_pow,hx,one_pow,one_mul]
    rw [← map_sum,sum_homogeneousComponent]

/-- The evaluation of the literal affine dehomogenization agrees
with evaluation on the inhomogeneous projective chart. -/
theorem eval_dehomAtOne {σ : Type*} (p : MvPolynomial (Option σ) ℂ) (x : σ → ℂ) :
    MvPolynomial.eval x (dehomAtOne p) = MvPolynomial.eval (Option.elim' 1 x) p := by
  have he : (MvPolynomial.eval x).comp dehomAtOne = MvPolynomial.eval (Option.elim' 1 x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [dehomAtOne,RingHom.comp_apply]
    · intro i
      cases i <;> simp [dehomAtOne,RingHom.comp_apply]
  exact congrArg (fun F : MvPolynomial (Option σ) ℂ →+* ℂ => F p) he

/-- On each fixed homogeneous degree affine dehomogenization is
injective. This rules out hidden kernels besides homogenizing
variable torsion in the graded quotient. -/
theorem dehomAtOne_injective_on_fixed_homogeneous_degree {σ : Type*} [Fintype σ]
    (d : ℕ) (p q : MvPolynomial (Option σ) ℂ)
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) (he : dehomAtOne p = dehomAtOne q) :
    p = q := by
  apply polynomial_eq_of_agree_on_basic_open _ _ (X none) (MvPolynomial.X_ne_zero _)
  intro x h
  have hx : x none ≠ 0 := by simpa using h
  let y : σ → ℂ := fun i => x (some i) / x none
  have he' : x = x none • Option.elim' 1 y := by
    ext i
    cases i with
    | none => simp
    | some i =>
      simp only [Pi.smul_apply,Option.elim'_some,smul_eq_mul,y]
      field_simp
  have hval := congrArg (MvPolynomial.eval y) he
  rw [eval_dehomAtOne,eval_dehomAtOne] at hval
  rw [he',homogeneous_eval_smul_affine_chart hp,homogeneous_eval_smul_affine_chart hq,hval]

#print axioms graded_ideal_element_homogenizes_within_ideal
#print axioms dehomAtOne_injective_on_fixed_homogeneous_degree
end PPTRank
