import Suite.FranklV10ShiftMarkedRows

namespace FranklV10ShiftMarkerSupport
open Finset FranklV10ShiftMarkedRows FranklV10ShiftMarkerProduct FranklV10MaskedCoarsen
noncomputable section
variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

def orRows (x y : R→I→Bool) := fun r i => x r i || y r i
def orMarkers (m l : I→Bool×Bool) := fun i => ((m i).1 || (l i).1,(m i).2 || (l i).2)
def orMarked (x y : R→I→Bool×Bool) := fun r i =>
  ((x r i).1 || (y r i).1,(x r i).2 || (y r i).2)

def markedImage (S : Finset (R→I→Bool)) : Finset (R→I→Bool×Bool) :=
  (univ×ˢS).image (fun mx => markRows mx.1 mx.2)

/-- The literal image of a union-closed set of rows under full-support
two-marker regularization is union-closed, not just approximately so. -/
theorem marked_image_union_closed (S : Finset (R→I→Bool))
    (hS : ∀ x∈S,∀ y∈S,orRows x y∈S) :
    ∀ x∈markedImage S,∀ y∈markedImage S,orMarked x y∈markedImage S := by
  intro a ha b hb
  obtain ⟨mx,hmx,rfl⟩ := mem_image.mp ha
  obtain ⟨ly,hly,rfl⟩ := mem_image.mp hb
  obtain ⟨_,hx⟩ := mem_product.mp hmx
  obtain ⟨_,hy⟩ := mem_product.mp hly
  refine mem_image.mpr ⟨(orMarkers mx.1 ly.1,orRows mx.2 ly.2),
    mem_product.mpr ⟨mem_univ _,hS _ hx _ hy⟩,?_⟩
  exact marked_rows_preserve_or mx.1 ly.1 mx.2 ly.2

def markedProbability (S : Finset (R→I→Bool)) (p : (R→I→Bool)→ℝ) (b : I→ℝ) (δ : ℝ) :
    (R→I→Bool×Bool)→ℝ :=
  fiberMass (univ×ˢS) (fun mx => markerLaw b δ mx.1*p mx.2) (fun mx => markRows mx.1 mx.2)

/-- Every actual marked output atom has a guaranteed mass from an
actual input-marker preimage. This is the minimum-mass bound used to
control the finite support-relative surprisal. -/
theorem marked_output_atom_floor (S : Finset (R→I→Bool)) (p : (R→I→Bool)→ℝ) (b : I→ℝ) (δ p₀ : ℝ)
    (hp₀ : 0≤p₀) (hp : ∀ x∈S,p₀≤p x)
    (hδ₀ : 0≤δ) (hδ : ∀ i,2*δ≤b i) (hb : ∀ i,2*b i≤1)
    {z : R→I→Bool×Bool} (hz : z∈markedImage S) :
    δ^(Fintype.card I)*p₀≤markedProbability S p b δ z := by
  obtain ⟨mx,hmx,he⟩ := mem_image.mp hz
  unfold markedProbability fiberMass
  have hn (w : (I→Bool×Bool)×(R→I→Bool)) (hw : w∈(univ×ˢS).filter (fun w => markRows w.1 w.2=z)) :
      0≤markerLaw b δ w.1*p w.2 :=
    mul_nonneg ((pow_nonneg hδ₀ _).trans (marker_law_lower b δ w.1 hδ₀ hδ hb))
      (hp₀.trans (hp w.2 (mem_product.mp (mem_filter.mp hw).1).2))
  have hm : mx ∈ (univ×ˢS).filter (fun w => markRows w.1 w.2=z) := mem_filter.mpr ⟨hmx,he⟩
  exact (mul_le_mul (marker_law_lower b δ mx.1 hδ₀ hδ hb) (hp mx.2 (mem_product.mp hmx).2)
    hp₀ ((pow_nonneg hδ₀ _).trans (marker_law_lower b δ mx.1 hδ₀ hδ hb))).trans (single_le_sum hn hm)

end
end FranklV10ShiftMarkerSupport
#print axioms FranklV10ShiftMarkerSupport.marked_image_union_closed
#print axioms FranklV10ShiftMarkerSupport.marked_output_atom_floor
