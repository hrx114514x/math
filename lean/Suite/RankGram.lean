import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Tactic

namespace PPTRank
section Gram
variable {A B E E' : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
variable {C : A → B → E} {Cp : A → B → E'}

/-- Cp uses the conjugated first input, so both functions use the same
first parameter in this statement. This is the crossed Choi Gram identity
in equations (1) of the two source manuscripts. -/
def CrossGram (C : A → B → E) (Cp : A → B → E') : Prop :=
  ∀ x z y w, inner (𝕜 := ℂ) (Cp x y) (Cp z w) =
    inner (𝕜 := ℂ) (C z y) (C x w)

theorem paired_zeros (h : CrossGram C Cp) (x : A) (y : B) :
    C x y = 0 ↔ Cp x y = 0 := by
  constructor
  · intro hz
    apply (@inner_self_eq_zero ℂ _ _ _ _).mp
    simpa [hz] using h x x y y
  · intro hz
    apply (@inner_self_eq_zero ℂ _ _ _ _).mp
    simpa [hz] using (h x x y y).symm

/-- The Gram identity makes product-zero row and column slices orthogonal,
in both the original and the partially transposed Gram spaces. -/
theorem orthog_of_product_zero (h : CrossGram C Cp) {x : A} {y : B}
    (hz : C x y = 0) (z : A) (w : B) :
    inner (𝕜 := ℂ) (C x w) (C z y) = 0 ∧
    inner (𝕜 := ℂ) (Cp x w) (Cp z y) = 0 := by
  constructor
  · simpa [(paired_zeros h x y).mp hz] using (h z x w y).symm
  · simpa [hz] using h x z w y

/-- Product-zero rectangles make mixed slices pairwise orthogonal. This
is the input to the dimension count in the compression-monotonicity proof. -/
theorem rectangular_orthog (h : CrossGram C Cp)
    (U : Set A) (V : Set B) (hz : ∀ x ∈ U, ∀ y ∈ V, C x y = 0)
    {x z : A} {y w : B} (hx : x ∈ U) (hy : y ∈ V) :
    inner (𝕜 := ℂ) (C x w) (C z y) = 0 :=
  (orthog_of_product_zero h (hz x hx y hy) z w).1

/-- Final Gram-space cancellation from three-by-n.tex after concurrency:
crossed identities plus vanishing on the indexed fibers and spanning imply
the projected extension term vanishes for every second input. -/
theorem projected_extension_zero {ι : Type*} (Bzero : ι → Set B)
    (D : B → E) (Dp : B → E')
    (hc : ∀ v w a, inner (𝕜 := ℂ) (D v) (C a w) =
      inner (𝕜 := ℂ) (Cp a v) (Dp w))
    (hd : ∀ i w, w ∈ Bzero i → Dp w = 0)
    (hspan : Submodule.span ℂ {q : E | ∃ i a w, w ∈ Bzero i ∧ C a w = q} = ⊤) :
    ∀ v, D v = 0 := by
  intro v
  apply (@inner_self_eq_zero ℂ _ _ _ _).mp
  have mem : D v ∈ Submodule.span ℂ {q : E | ∃ i a w, w ∈ Bzero i ∧ C a w = q} := by
    rw [hspan]
    trivial
  have vanish (q : E) (hq : q ∈ Submodule.span ℂ {q : E |
      ∃ i a w, w ∈ Bzero i ∧ C a w = q}) : inner (𝕜 := ℂ) (D v) q = 0 := by
    induction hq using Submodule.span_induction with
    | mem q hq =>
        obtain ⟨i,a,w,hw,rfl⟩ := hq
        rw [hc v w a, hd i w hw, inner_zero_right]
    | zero => simp
    | add u w hu hw ihu ihw => simp [inner_add_right, ihu, ihw]
    | smul a w hw ih => simp [inner_smul_right, ih]
  exact vanish _ mem


end Gram

#print axioms paired_zeros
#print axioms orthog_of_product_zero
#print axioms projected_extension_zero
end PPTRank
