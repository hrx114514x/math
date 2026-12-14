import Suite.PPTV15SeparableWitness
import Suite.PPTActivationEuclidean

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder InnerProductSpace
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "form" => LeanSuite.GlueV10.form

def euclideanVec (v : D→ℂ) : EuclideanSpace ℂ D := (WithLp.equiv _ _).symm v

theorem euclidean_inner_dot (a b : D→ℂ) :
    @inner ℂ _ _ (euclideanVec a) (euclideanVec b)=star a⬝ᵥb := by
  rw [euclideanVec,euclideanVec,EuclideanSpace.inner_piLp_equiv_symm,dotProduct_comm]

theorem euclidean_norm_quadSize (a : D→ℂ) : ‖euclideanVec a‖^2=quadSize a := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),euclidean_inner_dot]
  have e := form_one_real a
  unfold LeanSuite.GlueV10.form at e
  rw [Matrix.one_mulVec] at e
  rw [e]
  rfl

theorem euclidean_map_apply (M : Matrix D D ℂ) (v : D→ℂ) :
    (Matrix.toEuclideanCLM (n:=D) (𝕜:=ℂ)) M (euclideanVec v)=euclideanVec (M*ᵥv) := by
  rw [euclideanVec,euclideanVec,Matrix.toEuclideanCLM_piLp_equiv_symm,Matrix.toLin'_apply]

theorem euclidean_projection (P : Matrix D D ℂ)
    (hP : P.IsHermitian) (hPP : P*P=P) :
    PPTActivationProjectionGap.IsProjection ((Matrix.toEuclideanCLM (n:=D) (𝕜:=ℂ)) P) := by
  refine ⟨?_,?_⟩
  · change star ((Matrix.toEuclideanCLM (n:=D) (𝕜:=ℂ)) P)= (Matrix.toEuclideanCLM (n:=D) (𝕜:=ℂ)) P
    rw [← map_star]
    exact congrArg (Matrix.toEuclideanCLM (n:=D) (𝕜:=ℂ)) hP
  · rw [← map_mul,hPP]

theorem projection_form_quadSize (P : Matrix D D ℂ) (hP : P.IsHermitian) (hPP : P*P=P) (v : D→ℂ) :
    form P v v=(quadSize (P*ᵥv):ℂ) := by
  have h := LeanSuite.GlueV10.pullback_form (1:Matrix D D ℂ) P v
  rwa [(show Pᴴ=P from hP),Matrix.mul_one,hPP,form_one_real] at h

section unit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
variable [DecidableEq A] [DecidableEq B] [DecidableEq I]

/-- The matrix separable witness is a genuine uniform gap for an
actual finite list of coordinate orthogonal projectors, and for
the explicit normalized anchor decomposition on active supports. -/
theorem matrix_separable_witness_of_active_cover
    (P : I→Matrix A A ℂ) (Q : I→Matrix B B ℂ)
    (hp : ∀ i, (P i).IsHermitian) (hpi : ∀ i, P i*P i=P i)
    (hq : ∀ i, (Q i).IsHermitian) (hqi : ∀ i, Q i*Q i=Q i)
    (α : A→ℂ) (hy : (Metric.sphere (0:EuclideanSpace ℂ B) 1).Nonempty)
    (G : Finset (Finset I)) (s : Finset I→I→A→ℂ)
    (ha : ∀ S∈G, ∑ i∈S,s S i=α)
    (hs : ∀ S∈G, ∀ i∈S, P i*ᵥs S i=s S i)
    (hc : ∀ y : B→ℂ, y≠0 → ∃ S∈G, ∀ i∈S, Q i*ᵥy≠0) :
    ∃ c : ℝ, 0<c ∧ ∀ X : Matrix (A×B) (A×B) ℂ, productSeparable X →
      c*(((pairOuter α α) ⊗ₖ (1:Matrix B B ℂ))*X).trace.re ≤
        ∑ i,(((P i) ⊗ₖ (Q i))*X).trace.re := by
  let P' := fun i => (Matrix.toEuclideanCLM (n:=A) (𝕜:=ℂ)) (P i)
  let Q' := fun i => (Matrix.toEuclideanCLM (n:=B) (𝕜:=ℂ)) (Q i)
  have a' (S : Finset I) (hS : S∈G) : ∑ i∈S,euclideanVec (s S i)=euclideanVec α := by
    have e := congrArg ((WithLp.equiv 2 (A→ℂ)).symm) (ha S hS)
    simpa [euclideanVec] using e
  have h' (y : EuclideanSpace ℂ B) (h1 : ‖y‖=1) :
      ∃ S∈G, ∀ i∈S, Q' i y≠0 := by
    let b : B→ℂ := (WithLp.equiv _ _) y
    have e : euclideanVec b=y := (WithLp.equiv _ _).symm_apply_apply y
    have hz : b≠0 := by
      intro hz
      rw [← e,hz] at h1
      simpa [euclideanVec] using h1
    obtain ⟨S,hs,hn⟩ := hc b hz
    refine ⟨S,hs,fun i hi he => hn i hi ?_⟩
    rw [← e,euclidean_map_apply] at he
    exact (WithLp.equiv _ _).symm.injective (by simpa [euclideanVec] using he)
  obtain ⟨c,cp,h⟩ := actual_product_witness_mixtures (F:=Unit) P' Q'
    (fun i => euclidean_projection (P i) (hp i) (hpi i))
    (fun i => euclidean_projection (Q i) (hq i) (hqi i))
    (euclideanVec α) hy G (fun S i => euclideanVec (s S i)) a'
    (fun S hS i hi => by rw [euclidean_map_apply,hs S hS i hi]) h'
  refine ⟨c,cp,fun X hX => matrix_separable_witness_from_product P Q α c ?_ X hX⟩
  intro a b
  have hh := h (fun _ => euclideanVec a) (fun _ => euclideanVec b) (fun _ => 1) (by intros; norm_num)
  simp only [Fintype.sum_unique,one_mul,euclidean_inner_dot,P',Q',euclidean_map_apply,
    euclidean_norm_quadSize] at hh
  simp_rw [kronecker_product_form,projection_form_quadSize _ (hp _) (hpi _),
    projection_form_quadSize _ (hq _) (hqi _),form_one_real]
  have e := gramRankOne_form α a
  change form (pairOuter α α) a a=star (star α⬝ᵥa)*(star α⬝ᵥa) at e
  rw [e,Complex.star_def,← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_mul,Complex.ofReal_re,
    ← Complex.sq_norm]
  simp only [← Complex.ofReal_mul,Complex.ofReal_re]
  simpa only [mul_comm] using hh

#print axioms matrix_separable_witness_of_active_cover
end unit
end
end LeanSuite.PPTSlot
