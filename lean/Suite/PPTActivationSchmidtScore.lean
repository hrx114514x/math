import Suite.PPTActivationWitness
import Suite.PPTActivationHalfTraceObstruction
import Suite.PPTV22TraceProjective
import Suite.PPTV15DiagEnergy
import Suite.PPTV24QuantLocalSwitchGram
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 4300000
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq D]
local notation "form" => LeanSuite.GlueV10.form

theorem outer_schmidt_sum_bound (v : I→D→ℂ) :
    (((Fintype.card I:ℕ):ℂ)•(∑ i,pairOuter (v i) (v i)) -
      pairOuter (∑ i,v i) (∑ i,v i)).PosSemidef := by
  constructor
  · have herm (w : D→ℂ) : (pairOuter w w).IsHermitian := by
      ext i j
      simp [Matrix.conjTranspose_apply,pairOuter,mul_comm]
    change (_ - _)ᴴ=_
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,
      Complex.star_def,Complex.conj_natCast,(herm _).eq,fun i=>(herm (v i)).eq]
  · intro z
    change 0≤form ((_ : ℂ)•_ - _) z z
    have sub (P Q : Matrix D D ℂ) : form (P-Q) z z=form P z z-form Q z z := by
      simp [LeanSuite.GlueV10.form,Matrix.sub_mulVec,dotProduct_sub]
    have add (P : I→Matrix D D ℂ) : form (∑ i,P i) z z=∑ i,form (P i) z z := by
      exact slotForm_sum _ _
    simp only [sub,LeanSuite.GlueV10.form_smulM,add,pairOuter_form]
    have ev : star z ⬝ᵥ (∑ i,v i)=∑ i,star z ⬝ᵥ v i := slotEvaluation_sum z v
    rw [ev]
    let w (i : I) := star z ⬝ᵥ v i
    have eq (z : ℂ) : z*star z=((‖z‖^2:ℝ):ℂ) := by
      rw [Complex.star_def,Complex.mul_conj,Complex.sq_norm]
    simp only [eq,←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_sub]
    have h : ‖∑ i,w i‖^2≤(Fintype.card I:ℝ)*∑ i,‖w i‖^2 := by
      simpa using PPTActivationWitness.support_bound w Finset.univ (by simp)
    have hh := sub_nonneg.mpr h
    exact_mod_cast hh

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem score_bound_from_schmidt_atoms
    (W : Matrix (A×B) (A×B) ℂ) (pW : W.PosSemidef) (s : ℝ) (s0 : 0≤s)
    (unitBound : ∀ a : A→ℂ,∀ b : B→ℂ, quadSize a=1→quadSize b=1→
       (W*pairOuter (prodVec a b) (prodVec a b)).trace.re≤s)
    (r k : ℕ) (rk : r≤k) (a : Fin r→A→ℂ) (b : Fin r→B→ℂ)
    (la : Fin r→ℝ) (la0 : ∀ i,0≤la i)
    (au : ∀ i, quadSize (a i)=1) (bu : ∀ i, quadSize (b i)=1)
    (ψ : (A×B)→ℂ) (e : ψ=∑ i,((Real.sqrt (la i):ℝ):ℂ)•prodVec (a i) (b i))
    (mass : quadSize ψ=∑ i,la i) :
    (W*pairOuter ψ ψ).trace.re≤(k:ℝ)*s*(pairOuter ψ ψ).trace.re := by
  let v := fun i=>((Real.sqrt (la i):ℝ):ℂ)•prodVec (a i) (b i)
  have cap := outer_schmidt_sum_bound v
  rw [←show ψ=∑ i,v i from e,Fintype.card_fin] at cap
  have step := PPTActivationHalf.trace_weighted_re_le_from_psd_diff _ _ W cap pW
  have outer (i : Fin r) : pairOuter (v i) (v i)=(la i:ℂ)•pairOuter (prodVec (a i) (b i)) (prodVec (a i) (b i)) := by
    ext p q
    let c : ℂ := Real.sqrt (la i)
    have cc : c*c=(la i:ℂ) := by
      change (↑(Real.sqrt (la i)):ℂ)*(↑(Real.sqrt (la i)):ℂ)=_
      rw [←Complex.ofReal_mul,Real.mul_self_sqrt (la0 i)]
    change (c*prodVec (a i) (b i) p)*star (c*prodVec (a i) (b i) q)=
      (la i:ℂ)*(prodVec (a i) (b i) p*star (prodVec (a i) (b i) q))
    rw [←cc]
    simp only [star_mul',show star c=c from Complex.conj_ofReal _]
    ring
  simp only [Matrix.mul_smul, Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero] at step
  simp only [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum] at step
  simp only [trace_outer_self_real,mass]
  calc
    _≤(r:ℝ)*∑ i, (W*pairOuter (v i) (v i)).trace.re := step
    _≤(r:ℝ)*∑ i,la i*s := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      simp only [outer,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact mul_le_mul_of_nonneg_left (unitBound (a i) (b i) (au i) (bu i)) (la0 i)
    _≤(k:ℝ)*s*(∑ i,la i) := by
      rw [←Finset.sum_mul]
      calc
        _≤(k:ℝ)*((∑ i,la i)*s) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast rk) (mul_nonneg (Finset.sum_nonneg fun i _=>la0 i) s0)
        _=_ := by ring

#print axioms outer_schmidt_sum_bound
#print axioms score_bound_from_schmidt_atoms
end
end PPTActivationSchmidt
