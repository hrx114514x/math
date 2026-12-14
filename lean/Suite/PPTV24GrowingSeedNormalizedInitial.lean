import Suite.PPTV24GrowingSeedAnchorEntry
import Suite.PPTV24QuantNormalizePPTState
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL form)
noncomputable section
set_option maxHeartbeats 1200000
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
local notation "M" => Matrix (Fin 3×B) (Fin 3×B) ℂ

def seedCanonicalAnchor : Fin 3→ℂ := Pi.single 0 1

theorem seed_normalize_initial_ppt_anchor (d s : B→ℝ) (Q : B→B→ℝ) (h : ℝ)
    (pos : (growingSeedGram d Q h s).PosSemidef)
    (pL : ptLabel (growingSeedGram d Q h s)=growingSeedGram d Q h s)
    (pW : ptWord (growingSeedGram d Q h s)=growingSeedGram d Q h s) :
    let X := growingSeedGram d Q h s
    let Y := (Fintype.card B:ℂ)⁻¹ • X
    Y.PosSemidef ∧ ptLabel Y=Y ∧ ptWord Y=Y ∧
      form (marginalL Y) seedCanonicalAnchor seedCanonicalAnchor=1 ∧
      ∀ v,Y*ᵥv=0 ↔ X*ᵥv=0 := by
  dsimp only
  let X := growingSeedGram d Q h s
  let Y := (Fintype.card B:ℂ)⁻¹ • X
  have scal : (((Fintype.card B:ℝ)⁻¹:ℝ):ℂ)=(Fintype.card B:ℂ)⁻¹ := by
    rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  have ps : Y.PosSemidef := by
    change ((Fintype.card B:ℂ)⁻¹ • X).PosSemidef
    rw [←scal]
    exact LeanSuite.GlueV10.real_smul_psd _ (by positivity) pos
  have a : form (marginalL Y) seedCanonicalAnchor seedCanonicalAnchor=(marginalL Y) 0 0 := by
    have s0 : star (Pi.single (0:Fin 3) (1:ℂ) : Fin 3→ℂ)=Pi.single 0 1 := by
      funext k
      simp [Pi.star_apply,Pi.single_apply]
    unfold form seedCanonicalAnchor
    rw [s0]
    simp [dotProduct,Matrix.mulVec,Fin.sum_univ_three,Pi.single_apply]
  have Y0 : (marginalL Y) 0 0=1 := seed_gram_anchor_normalized_marginal d s Q h
  refine ⟨ps,?_,?_,a.trans Y0,?_⟩
  · exact congrArg (fun Y : M=>(Fintype.card B:ℂ)⁻¹ • Y) pL
  · exact congrArg (fun Y : M=>(Fintype.card B:ℂ)⁻¹ • Y) pW
  · intro v
    rw [Matrix.smul_mulVec_assoc]
    have nz : (Fintype.card B:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    simp [nz]

#print axioms seed_normalize_initial_ppt_anchor
end
end LeanSuite.PPTSlot
