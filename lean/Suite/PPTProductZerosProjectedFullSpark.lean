import Suite.PPTProductZerosSymmetricMonomials
import Suite.PPTProductZerosSymmetricDimension
import Suite.PPTProductZerosPencilEveryDegreeAllMinors
import Mathlib.Algebra.BigOperators.Fin

namespace LeanSuite.PPTSlot
open Finset Matrix
open scoped BigOperators Matrix

theorem pencil_hist_sum_three {n : ℕ} (a : PencilInputPowerHist n) :
    a.val 0+a.val 1+a.val 2=n := by
  obtain ⟨u,E⟩ := a.property
  rw [←E,←Fin.sum_univ_three]
  exact (Finset.card_eq_sum_card_fiberwise (f:=u) (s:=univ) (t:=univ)
    (by intro i H; exact mem_univ _) : (univ : Finset (Fin n)).card=_
    ).symm.trans (by simp)

def pencilHistChartPair {n : ℕ} (a : PencilInputPowerHist n) : Sym2 (Fin (n+1)) :=
  Sym2.mk (⟨a.val 0,by have H := pencil_hist_sum_three a; omega⟩,
    ⟨a.val 0+a.val 1,by have H := pencil_hist_sum_three a; omega⟩)

theorem pencil_hist_chart_exponents {n : ℕ} (a : PencilInputPowerHist n) :
    pencilTriangleExponents n (pencilHistChartPair a)=(a.val 0,a.val 1) := by
  let lo : Fin (n+1) := ⟨a.val 0,by have H := pencil_hist_sum_three a; omega⟩
  let hi : Fin (n+1) := ⟨a.val 0+a.val 1,by have H := pencil_hist_sum_three a; omega⟩
  have LH : lo≤hi := by change a.val 0≤a.val 0+a.val 1; omega
  change ((min lo hi).val,(max lo hi).val-(min lo hi).val)=(a.val 0,a.val 1)
  rw [min_eq_left LH,max_eq_right LH]
  exact Prod.ext rfl (Nat.add_sub_cancel_left _ _)

theorem pencil_hist_chart_injective (n : ℕ) :
    Function.Injective (pencilHistChartPair (n:=n)) := by
  intro a b E
  have EE := congrArg (pencilTriangleExponents n) E
  rw [pencil_hist_chart_exponents,pencil_hist_chart_exponents] at EE
  have E0 := congrArg Prod.fst EE
  have E1 := congrArg Prod.snd EE
  have H := pencil_hist_sum_three a
  have J := pencil_hist_sum_three b
  apply Subtype.ext
  funext i
  fin_cases i
  · exact E0
  · exact E1
  · change a.val 2=b.val 2
    change a.val 0=b.val 0 at E0
    change a.val 1=b.val 1 at E1
    omega

noncomputable def pencilHistChartEquiv (n : ℕ) :
    PencilInputPowerHist n ≃ Sym2 (Fin (n+1)) := by
  classical
  apply Equiv.ofBijective pencilHistChartPair
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨pencil_hist_chart_injective n,?_⟩
  simp only [pencil_input_symmetric_dimension,Sym2.card,Fintype.card_fin]

theorem pencil_actual_chart_projected_coordinate {n : ℕ} (z t : ℂ) (a : PencilInputPowerHist n) :
    ((pencilInputSymInclusionC n)ᴴ *ᵥ pencilInputPureTensor (growingSeedChart z t)) a =
      (↑(Real.sqrt ((pencilInputPowerFiber a).card:ℝ)):ℂ)*
        (z^(a.val 0)*t^(a.val 1)) := by
  rw [pencil_actual_input_projected_monomial,Fin.prod_univ_three]
  simp [growingSeedChart]

/-- Transport a full-spark chart determinant to the actual, normalized
symmetric-power row-selection matrix in the rectangular construction.
Positive histogram normalizations are literal column scalings. -/
theorem pencil_actual_projected_minor_nonzero {b n : ℕ}
    (Z : Sym2 (Fin b)→ℂ × ℂ × ℂ × (Fin b→ℂ))
    (D : ∀ q : Sym2 (Fin (n+1))↪Sym2 (Fin b),
      seedFamilyMonomialDet (pencilTriangleExponents n) q Z≠0)
    (e : PencilInputPowerHist n↪Sym2 (Fin b)) :
    (Matrix.of fun a c=>((pencilInputSymInclusionC n)ᴴ *ᵥ
      pencilInputPureTensor (growingSeedChart (Z (e a)).2.1 (Z (e a)).2.2.1)) c).det≠0 := by
  classical
  let T := pencilHistChartEquiv n
  let q : Sym2 (Fin (n+1))↪Sym2 (Fin b) := T.symm.toEmbedding.trans e
  let A : Matrix (Sym2 (Fin (n+1))) (Sym2 (Fin (n+1))) ℂ :=
    Matrix.of fun i j=>(Z (q j)).2.1^(pencilTriangleExponents n i).1*
      (Z (q j)).2.2.1^(pencilTriangleExponents n i).2
  let B : Matrix (PencilInputPowerHist n) (PencilInputPowerHist n) ℂ := reindex T.symm T.symm Aᵀ
  let diag : PencilInputPowerHist n→ℂ := fun a=>Real.sqrt ((pencilInputPowerFiber a).card:ℝ)
  have Bdet : B.det≠0 := by
    change (reindex T.symm T.symm Aᵀ).det≠0
    rw [det_reindex_self,det_transpose]
    exact D q
  have den : ∀ a,diag a≠0 := by
    intro a
    change ((Real.sqrt ((pencilInputPowerFiber a).card:ℝ):ℝ):ℂ)≠0
    exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.mpr (pencilInputPowerFiber_pos a))).ne'
  have E : (Matrix.of fun a c=>((pencilInputSymInclusionC n)ᴴ *ᵥ
      pencilInputPureTensor (growingSeedChart (Z (e a)).2.1 (Z (e a)).2.2.1)) c)
      = B * diagonal diag := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_diagonal,pencil_actual_chart_projected_coordinate]
    have EQ : q (T i)=e i := by simp [q]
    have EC : pencilTriangleExponents n (T j)=(j.val 0,j.val 1) := pencil_hist_chart_exponents j
    change diag j*((Z (e i)).2.1^j.val 0*(Z (e i)).2.2.1^j.val 1) =
      ((Z (q (T i))).2.1^(pencilTriangleExponents n (T j)).1*
        (Z (q (T i))).2.2.1^(pencilTriangleExponents n (T j)).2)*diag j
    rw [EQ,EC,mul_comm (diag j)]
  rw [E,det_mul,det_diagonal]
  exact mul_ne_zero Bdet (prod_ne_zero_iff.mpr fun a _=>den a)

end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_actual_projected_minor_nonzero
