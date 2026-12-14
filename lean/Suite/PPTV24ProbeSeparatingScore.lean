import Suite.PPTV24ProductProbeMeasurement
import Suite.PPTV22SeparableCompact
import Suite.FranklV22ThreeCopyCompactHull
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
local notation "C" => Matrix (A×B) (A×B) ℂ
local notation "O" => probeOutcome A × probeOutcome B

def probeLawLinear : C →ₗ[ℝ] (O→ℝ) where
  toFun X i := productProbeLaw X i.1 i.2
  map_add' X Y := by ext i; simp [productProbeLaw,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  map_smul' r X := by ext i; simp [productProbeLaw,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]

def normalizedProductSep (A B : Type) [Fintype A] [Fintype B] :=
  {X : Matrix (A×B) (A×B) ℂ | productSeparable X ∧ X.trace.re=1}

theorem normalizedProductSep_compact : IsCompact (normalizedProductSep A B) := by
  have h : normalizedProductSep A B = convexHull ℝ (localUnitProjectors A B) ∩ {X:C | X.trace.re=1} := by
    ext X
    change (productSeparable X ∧ X.trace.re=1) ↔ (_ ∧ X.trace.re=1)
    constructor
    · rintro ⟨h,g⟩
      exact ⟨by simpa using (bounded_sep_iff 1 zero_lt_one X g.le).mp h,g⟩
    · rintro ⟨h,g⟩
      exact ⟨(bounded_sep_iff 1 zero_lt_one X g.le).mpr (by simpa using h),g⟩
  rw [h]
  exact (FranklV22ThreeCopyCompactHull.compact_convexHull (compact_localUnitProjectors (A:=A) (B:=B))).inter_right
    (isClosed_eq (by unfold Matrix.trace Matrix.diag; fun_prop) continuous_const)

theorem normalizedProductSep_convex : Convex ℝ (normalizedProductSep A B) := by
  intro X hX Y hY a b ha hb hab
  rcases hX with ⟨hX,tX⟩
  rcases hY with ⟨hY,tY⟩
  refine ⟨productSeparable_isConvex hX hY ha hb hab, ?_⟩
  simp [Matrix.trace_add,Matrix.trace_smul,Complex.real_smul,Complex.mul_re,tX,tY,hab]

theorem productSeparable_isHermitian_local (X : C) (h : productSeparable X) : X.IsHermitian := by
  rcases h with ⟨n,u,v,w,hw,rfl⟩
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, pairOuter, star_mul',mul_comm,mul_left_comm]

theorem probeLaw_strict_separation (ω : C) (hω : ω.IsHermitian) (hsep : ¬ productSeparable ω) :
    ∃ (L : (O→ℝ) →L[ℝ] ℝ) (a : ℝ), L (probeLawLinear ω)>a ∧
      ∀ X ∈ normalizedProductSep A B, L (probeLawLinear X)<a := by
  let S : Set (O→ℝ) := probeLawLinear '' normalizedProductSep A B
  have hc : IsCompact S := normalizedProductSep_compact.image probeLawLinear.continuous_of_finiteDimensional
  have hv : Convex ℝ S := normalizedProductSep_convex.linear_image probeLawLinear
  have hh : probeLawLinear ω ∉ S := by
    rintro ⟨X,hX,eq⟩
    apply hsep
    have e : X=ω := productProbeLaw_injective_hermitian X ω
      (productSeparable_isHermitian_local X hX.1) hω
      (fun i j => congrFun eq (i,j))
    exact e ▸ hX.1
  obtain ⟨L,a,lo,hi⟩ := geometric_hahn_banach_closed_point hv hc.isClosed hh
  exact ⟨L,a,hi,fun X hX => lo _ ⟨X,hX,rfl⟩⟩


theorem normalized_score_from_linear {I : Type} [Fintype I]
    (L : (I→ℝ) →L[ℝ] ℝ) :
    ∃ (z : I→ℝ) (a b : ℝ), 0<a ∧ (∀ i, 0≤z i ∧ z i≤1) ∧
      ∀ p : I→ℝ, (∑ i,p i)=1 → (∑ i,p i*z i)=a*L p+b := by
  classical
  let w (i : I) : ℝ := L (Pi.single i 1)
  let m := 1+∑ i,|w i|
  have m0 : 0<m := by dsimp [m]; positivity
  have mb (i : I) : |w i| ≤ m := by
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)).trans (by dsimp [m]; linarith)
  have lw (p : I→ℝ) : L p=∑ i,p i*w i := by
    have e : (∑ i,p i • (Pi.single i 1 : I→ℝ))=p := by
      ext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i hi hij
        simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · simp
    calc
      L p = L (∑ i,p i • (Pi.single i 1 : I→ℝ)) := congrArg L e.symm
      _ = _ := by simp [w]
  refine ⟨fun i => (w i+m)/(2*m), (2*m)⁻¹, 1/2, by positivity,?_,?_⟩
  · intro i
    have b := abs_le.mp (mb i)
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · exact (div_le_one (by positivity)).mpr (by linarith)
  · intro p hp
    simp_rw [← mul_div_assoc,mul_add]
    rw [← Finset.sum_div,Finset.sum_add_distrib,← lw,← Finset.sum_mul,hp]
    field_simp
    ring

theorem actual_product_probe_separating_score (ω : C) (hω : ω.IsHermitian)
    (ht : ω.trace.re=1) (hsep : ¬ productSeparable ω) :
    ∃ (z : O→ℝ) (q p : ℝ), q<p ∧ (∀ i, 0≤z i ∧ z i≤1) ∧
      (∑ i,probeLawLinear ω i*z i)=p ∧
      ∀ X ∈ normalizedProductSep A B, (∑ i,probeLawLinear X i*z i)≤q := by
  obtain ⟨L,c,hi,lo⟩ := probeLaw_strict_separation ω hω hsep
  obtain ⟨z,a,b,ha,hz,he⟩ := normalized_score_from_linear L
  have norm (X : C) (h : X.trace.re=1) : (∑ i,probeLawLinear X i)=1 := by
    change (∑ i : O,productProbeLaw X i.1 i.2)=1
    rw [Fintype.sum_prod_type,productProbeLaw_sum,h]
  refine ⟨z,a*c+b,a*L (probeLawLinear ω)+b,?_,hz,he _ (norm ω ht),?_⟩
  · linarith [mul_lt_mul_of_pos_left hi ha]
  · intro X hX
    rw [he _ (norm X hX.2)]
    linarith [mul_lt_mul_of_pos_left (lo X hX) ha]

#print axioms actual_product_probe_separating_score

end
end LeanSuite.PPTSlot
