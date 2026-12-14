import Suite.PPTProductZerosInitialInterpolation
import Mathlib.Algebra.MvPolynomial.CommRing

namespace LeanSuite.PPTSlot
open scoped BigOperators
open MvPolynomial
noncomputable section
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "Poly" => MvPolynomial Bool ℝ

def pencilAffineLine (d : B → ℝ) (i : B) : Poly :=
  X false + X true * C (d i) + C ((d i)^2)

def pencilAffineSecant (d : B → ℝ) (p : PencilOff B) : Poly :=
  X false + C (2*(d p.val.1+d p.val.2))*X true - C (2*d p.val.1*d p.val.2)

def pencilInterpolatePoly (d : B → ℝ) : PencilLabels B → Poly
  | .inl i => ∏ k ∈ Finset.univ.erase i, pencilAffineLine d k
  | .inr p => pencilAffineSecant d p *
      ∏ k ∈ (Finset.univ.erase p.val.1).erase p.val.2, pencilAffineLine d k

def pencilEval (z : ℝ × ℝ) : Poly →+* ℝ := eval (fun k => if k then z.2 else z.1)

theorem pencil_eval_affine_line (d : B → ℝ) (i : B) (z : ℝ × ℝ) :
    pencilEval z (pencilAffineLine d i) = lineValue d i z := by
  simp [pencilEval,pencilAffineLine,lineValue]

theorem pencil_eval_affine_secant (d : B → ℝ) (p : PencilOff B) (z : ℝ × ℝ) :
    pencilEval z (pencilAffineSecant d p) = singletonSecant d p z := by
  simp [pencilEval,pencilAffineSecant,singletonSecant]

theorem pencil_eval_interpolate_poly (d : B → ℝ) (p : PencilLabels B) (z : ℝ × ℝ) :
    pencilEval z (pencilInterpolatePoly d p) = pencilCardinalProduct d p z := by
  cases p <;> simp [pencilInterpolatePoly,pencilCardinalProduct,pencil_eval_affine_line,
    pencil_eval_affine_secant,map_prod]

theorem pencil_line_degree_le (d : B → ℝ) (i : B) :
    (pencilAffineLine d i).totalDegree ≤ 1 := by
  have m := totalDegree_mul (X true : Poly) (C (d i))
  have a := totalDegree_add (X false : Poly) (X true * C (d i))
  have b := totalDegree_add (X false + X true * C (d i) : Poly) (C ((d i)^2))
  simp only [totalDegree_X,totalDegree_C,Nat.add_zero,Nat.max_zero] at m a b
  exact b.trans (a.trans (max_le le_rfl m))

theorem pencil_secant_degree_le (d : B → ℝ) (p : PencilOff B) :
    (pencilAffineSecant d p).totalDegree ≤ 1 := by
  let V : Poly := C (2*(d p.val.1+d p.val.2))*X true
  have m : V.totalDegree ≤ 1 := by
    unfold V
    simpa only [totalDegree_X,totalDegree_C,Nat.zero_add] using
      totalDegree_mul (C (2*(d p.val.1+d p.val.2)) : Poly) (X true)
  have a := totalDegree_add (X false : Poly) V
  have b := totalDegree_sub_C_le ((X false : Poly) + V) (2*d p.val.1*d p.val.2)
  rw [totalDegree_X] at a
  exact b.trans (a.trans (max_le le_rfl m))

theorem pencil_interpolate_poly_degree (d : B → ℝ) (p : PencilLabels B) :
    (pencilInterpolatePoly d p).totalDegree ≤ Fintype.card B - 1 := by
  classical
  have bd (s : Finset B) : (∏ k ∈ s, pencilAffineLine d k).totalDegree ≤ s.card := by
    apply (totalDegree_finset_prod s _).trans
    calc
      (∑ k ∈ s, (pencilAffineLine d k).totalDegree) ≤ ∑ _ ∈ s, (1:ℕ) :=
        Finset.sum_le_sum (fun k _ => pencil_line_degree_le d k)
      _ = s.card := by simp
  cases p with
  | inl i =>
    simpa [pencilInterpolatePoly,Finset.card_erase_of_mem (Finset.mem_univ i)] using
      bd (Finset.univ.erase i)
  | inr p =>
    let S := (Finset.univ.erase p.val.1).erase p.val.2
    have hp : p.val.2 ∈ Finset.univ.erase p.val.1 := by
      simp [ne_of_gt p.property]
    have card₀ := Finset.card_erase_add_one hp
    have card₁ := Finset.card_erase_add_one (Finset.mem_univ p.val.1)
    simp only [Finset.card_univ] at card₁
    have h := add_le_add (pencil_secant_degree_le d p) (bd S)
    have h' := (totalDegree_mul (pencilAffineSecant d p) (∏ k ∈ S, pencilAffineLine d k)).trans h
    change (pencilInterpolatePoly d (.inr p)).totalDegree ≤ _
    exact h'.trans (by dsimp [S]; omega)

/-- Literal degree-(b-1) interpolation polynomials at the h=0
base points of Product Zeros, with no analytic continuation assumed. -/
theorem pencil_base_polynomial_interpolation (d : B → ℝ)
    (dp : ∀ k,0 < d k) (hd : Function.Injective d) (p : PencilLabels B) :
    ∃ P : Poly, P.totalDegree ≤ Fintype.card B - 1 ∧
      ∀ q, pencilEval (pencilPoint d q) P = if p = q then 1 else 0 := by
  classical
  let c := (pencilCardinalProduct d p (pencilPoint d p))⁻¹
  refine ⟨C c * pencilInterpolatePoly d p, ?_, ?_⟩
  · have h := totalDegree_mul (C c : Poly) (pencilInterpolatePoly d p)
    rw [totalDegree_C,Nat.zero_add] at h
    exact h.trans (pencil_interpolate_poly_degree d p)
  · intro q
    rw [map_mul,pencil_eval_interpolate_poly]
    have ev : pencilEval (pencilPoint d q) (C c : Poly) = c := by simp [pencilEval]
    rw [ev]
    change c*pencilCardinalProduct d p (pencilPoint d q) = _
    rw [mul_comm,←div_eq_mul_inv]
    exact pencil_initial_cardinal_evaluation d dp hd p q

theorem pencil_base_evaluation_surjective (d : B → ℝ)
    (dp : ∀ k,0 < d k) (hd : Function.Injective d) (v : PencilLabels B → ℝ) :
    ∃ P : Poly, P.totalDegree ≤ Fintype.card B - 1 ∧
      ∀ q, pencilEval (pencilPoint d q) P = v q := by
  classical
  choose A hA eA using pencil_base_polynomial_interpolation d dp hd
  refine ⟨∑ p, C (v p) * A p, totalDegree_finsetSum_le (fun p _ => ?_), ?_⟩
  · have h := totalDegree_mul (C (v p) : Poly) (A p)
    rw [totalDegree_C,Nat.zero_add] at h
    exact h.trans (hA p)
  · intro q
    rw [map_sum]
    simp only [map_mul,eA]
    have ev (c : ℝ) : pencilEval (pencilPoint d q) (C c : Poly) = c := by simp [pencilEval]
    simp [ev,Finset.sum_ite_eq',eq_comm]

#print axioms pencil_base_polynomial_interpolation
#print axioms pencil_base_evaluation_surjective
end
end LeanSuite.PPTSlot

