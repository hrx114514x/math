import Suite.PPTV23SeparableInteriorExpansion

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ

abbrev probeTag (A : Type) := (A×A)×Bool
abbrev probeOutcome (A : Type) := probeTag A×Bool

def localHermProbe (p : probeTag A) : M :=
  if p.2 then matrixHermImag (Matrix.stdBasisMatrix p.1.1 p.1.2 1)
  else matrixHermReal (Matrix.stdBasisMatrix p.1.1 p.1.2 1)

def localProbeEffect (p : probeOutcome A) : M :=
  (((2*(Fintype.card (probeTag A):ℝ))⁻¹:ℝ):ℂ) •
    (if p.2 then (1:M)+localHermProbe p.1 else 1-localHermProbe p.1)

theorem localHermProbe_herm (p : probeTag A) : (localHermProbe p).IsHermitian := by
  unfold localHermProbe
  split
  · exact matrixHermImag_herm _
  · exact matrixHermReal_herm _

theorem localHermProbe_mass (p : probeTag A) : entryMass (localHermProbe p)≤1 := by
  unfold localHermProbe
  split
  · exact (matrixHermImag_mass _).trans_eq (entryMass_matrixUnit _ _)
  · exact (matrixHermReal_mass _).trans_eq (entryMass_matrixUnit _ _)

theorem localProbeEffect_PSD (p : probeOutcome A) : (localProbeEffect p).PosSemidef := by
  unfold localProbeEffect
  apply LeanSuite.GlueV10.real_smul_psd _ (by positivity)
  split
  · exact unit_add_psd_of_entryMass _ (localHermProbe_herm p.1) (localHermProbe_mass p.1)
  · exact unit_sub_psd_of_entryMass _ (localHermProbe_herm p.1) (localHermProbe_mass p.1)

theorem localProbeEffect_sum : (∑ p : probeOutcome A,localProbeEffect p)=(1:M) := by
  rw [Fintype.sum_prod_type]
  have h (p : probeTag A) : (∑ s : Bool,localProbeEffect (p,s)) =
      (((Fintype.card (probeTag A):ℝ)⁻¹:ℝ):ℂ)•(1:M) := by
    rw [Fintype.sum_bool]
    simp only [localProbeEffect,if_true,Bool.false_eq_true,if_false,←smul_add]
    have e : (1:M)+localHermProbe p + (1-localHermProbe p)=(2:ℂ)•(1:M) := by module
    rw [e,smul_smul]
    congr 1
    push_cast
    ring
  simp only [h,Finset.sum_const,Finset.card_univ]
  rw [←Nat.cast_smul_eq_nsmul ℂ (Fintype.card (probeTag A)),smul_smul]
  have c : ((Fintype.card (probeTag A):ℕ):ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Complex.ofReal_inv,Complex.ofReal_natCast,mul_inv_cancel₀ c,one_smul]

theorem localHermProbe_from_effect_pair (p : probeTag A) :
    localHermProbe p=(Fintype.card (probeTag A):ℂ)•
        (localProbeEffect (p,true)-localProbeEffect (p,false)) := by
  simp only [localProbeEffect,if_true,Bool.false_eq_true,if_false,←smul_sub,smul_smul]
  have e : (1:M)+localHermProbe p-(1-localHermProbe p)=(2:ℂ)•localHermProbe p := by module
  rw [e,smul_smul]
  have c : ((Fintype.card (probeTag A):ℕ):ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have coeff : (((Fintype.card (probeTag A):ℕ):ℂ)*
      (((2*(Fintype.card (probeTag A):ℝ))⁻¹:ℝ):ℂ))*2=1 := by push_cast; field_simp; ring
  rw [coeff,one_smul]

#print axioms localProbeEffect_sum
#print axioms localHermProbe_from_effect_pair
end
end LeanSuite.PPTSlot
