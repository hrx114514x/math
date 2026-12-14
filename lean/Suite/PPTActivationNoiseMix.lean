import Suite.PPTActivationNoiseSpectral
import Suite.PPTActivationActualRepresentedSeed
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open PPTActivationEffects
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

def finiteMaximallyMixed : Matrix D D ℂ := (((Fintype.card D:ℝ)⁻¹:ℝ):ℂ)•1

theorem finite_maxmix_trace : (finiteMaximallyMixed (D:=D)).trace=1 := by
  rw [finiteMaximallyMixed,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  exact inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos (α:=D)).ne')

theorem finite_maxmix_posDef : (finiteMaximallyMixed (D:=D)).PosDef := by
  have p : 0<((Fintype.card D:ℝ)⁻¹:ℝ) := by
    positivity
  have eq : finiteMaximallyMixed (D:=D)=Matrix.diagonal (fun _ => (((Fintype.card D:ℝ)⁻¹:ℝ):ℂ)) := by
    ext i j
    by_cases e : i=j <;> simp [finiteMaximallyMixed, Matrix.diagonal_apply,Matrix.one_apply,e]
  rw [eq]
  exact Matrix.PosDef.diagonal (fun _=>by exact_mod_cast p)

theorem convex_noise_mix_full_rank
    (A B : Matrix D D ℂ) (a : A.PosSemidef) (b : B.PosDef) (t : ℝ) (t0 : 0≤t) (t1 : t<1) :
    (convexNoiseMix t A B).PosDef := by
  have aP := nonneg_smul a t0
  have bP := nonneg_smul b.posSemidef (sub_nonneg.mpr t1.le)
  refine ⟨aP.1.add bP.1,?_⟩
  intro x x0
  have p : 0<((1-t:ℝ):ℂ) := by exact_mod_cast (sub_pos.mpr t1)
  unfold convexNoiseMix
  rw [Matrix.add_mulVec,dotProduct_add]
  apply add_pos_of_nonneg_of_pos (aP.2 x)
  rw [Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
  exact mul_pos p (b.2 x x0)

theorem convex_noise_mix_trace
    (A B : Matrix D D ℂ) (a : A.trace=1) (b : B.trace=1) (t : ℝ) :
    (convexNoiseMix t A B).trace=1 := by
  simp [convexNoiseMix,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,a,b,Complex.ofReal_sub]

theorem mix_maximally_mixed_PPT {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (R : Matrix (A×B) (A×B) ℂ) (p : PPTActivationRepresented.PPTChoiPositive R)
    (t : ℝ) (t0 : 0≤t) (t1 : t<1) :
    (convexNoiseMix t R finiteMaximallyMixed).PosDef ∧
    PPTActivationRepresented.PPTChoiPositive (convexNoiseMix t R finiteMaximallyMixed) := by
  have e : ptWord (convexNoiseMix t R finiteMaximallyMixed)=convexNoiseMix t (ptWord R) finiteMaximallyMixed := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [convexNoiseMix,finiteMaximallyMixed,ptWord,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply]
    by_cases h1 : a=c <;> by_cases h2 : b=d <;> simp [h1,h2,Ne.symm]
  have pa := convex_noise_mix_full_rank _ _ p.1 finite_maxmix_posDef t t0 t1
  exact ⟨pa,⟨pa.posSemidef,e ▸ (convex_noise_mix_full_rank _ _ p.2 finite_maxmix_posDef t t0 t1).posSemidef⟩⟩

#print axioms finite_maxmix_posDef
#print axioms mix_maximally_mixed_PPT
end
end PPTActivationSchmidt
