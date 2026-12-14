import Suite.Glue55ExtremeInv
import Suite.Glue55ExtremeData

namespace LeanSuite.Glue55
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev entry (i j : A25) := (⟨j.val/5*5+i.val%5, by have := i.isLt; have := j.isLt; omega⟩ : A25)
abbrev flat : HIdx ≃ Fin 81 := finProdFinEquiv

def selected (i : HIdx) : A16 × A25 := constraints[(flat i).val]?.getD (0,0)
def anchorRow (i : HIdx) : Prop := (flat i).val = 80
instance (i : HIdx) : Decidable (anchorRow i) := by unfold anchorRow; infer_instance

def certZ : Matrix HIdx HIdx ℤ := fun i t =>
  if anchorRow i then (if t = (0,0) then 1 else 0)
  else ∑ j : A25, KZ (selected i).1 j *
      (UZ (entry j (selected i).2) t.1 * UZ (entry (selected i).2 j) t.2)

instance : Fact (Nat.Prime 1009) := ⟨by native_decide⟩
abbrev ModP := ZMod 1009
def certMod : Matrix HIdx HIdx ModP := (Int.castRingHom ModP).mapMatrix certZ

def inverseMod : Matrix HIdx HIdx ModP := fun i j =>
  ((intTab 81 81 inverseModData (flat i) (flat j) : ℤ) : ModP)

def certFast : Matrix HIdx HIdx ModP := fun i j =>
  ((intTab 81 81 certificateModData (flat i) (flat j) : ℤ) : ModP)

theorem cert_fast_correct : certFast = certMod := by
  ext i j
  exact (show ∀ i j : HIdx, certFast i j = certMod i j from by native_decide) i j

theorem cert_inverse : inverseMod * certMod = 1 := by
  rw [← cert_fast_correct]
  ext i j
  exact (show ∀ i j : HIdx, (inverseMod * certFast) i j =
    (1 : Matrix HIdx HIdx ModP) i j from by native_decide) i j

def certC : Matrix HIdx HIdx ℂ := (Int.castRingHom ℂ).mapMatrix certZ

theorem cert_injective : Function.Injective certC.mulVec := by
  have hm : Function.Injective certMod.mulVec := by
    intro v w h
    simpa [Matrix.mulVec_mulVec, cert_inverse] using congrArg inverseMod.mulVec h
  have hdm : certMod.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det certMod).mp (Matrix.mulVec_injective_iff_isUnit.mp hm)).ne_zero
  have hd : certZ.det ≠ 0 := by
    intro hz
    apply hdm
    rw [certMod, ← RingHom.map_det, hz, map_zero]
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det certC).mpr
  apply Ne.isUnit
  rw [certC, ← RingHom.map_det]
  exact (map_ne_zero_iff (Int.castRingHom ℂ) (Int.cast_injective)).mpr hd

#print axioms cert_injective
end LeanSuite.Glue55
