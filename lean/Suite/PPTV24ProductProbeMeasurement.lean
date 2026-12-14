import Suite.PPTV15ChoiPSD
import Suite.PPTV24LocalProbePOVM
import Suite.PPTV15SupportedTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
local notation "C" => Matrix (A×B) (A×B) ℂ
local notation "MA" => Matrix A A ℂ
local notation "MB" => Matrix B B ℂ

def productProbeLaw (X : C) (i : probeOutcome A) (j : probeOutcome B) : ℝ :=
  (((localProbeEffect i)⊗ₖ(localProbeEffect j))*X).trace.re

def traceProbe (X : C) : C→ₗ[ℝ]ℝ where
  toFun D := (D*X).trace.re
  map_add' U V := by simp [Matrix.add_mul,Matrix.trace_add,Complex.add_re]
  map_smul' t D := by
    change (((t:ℂ)•D)*X).trace.re=t*(D*X).trace.re
    simp [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re]

def kronLeft (Y : MB) : MA→ₗ[ℝ]C where
  toFun U := U⊗ₖY
  map_add' U V := Matrix.add_kronecker U V Y
  map_smul' t U := Matrix.smul_kronecker t U Y

def kronRight (U : MA) : MB→ₗ[ℝ]C where
  toFun V := U⊗ₖV
  map_add' V W := Matrix.kronecker_add U V W
  map_smul' t V := Matrix.kronecker_smul t U V

theorem productProbeLaw_nonneg (X : C) (p : X.PosSemidef) (i : probeOutcome A) (j : probeOutcome B) :
    0≤productProbeLaw X i j :=
  psd_product_trace_re_nonneg _ X (kronecker_psd_explicit _ _ (localProbeEffect_PSD i) (localProbeEffect_PSD j)) p

theorem productProbeLaw_sum (X : C) :
    (∑ i : probeOutcome A,∑ j : probeOutcome B,productProbeLaw X i j)=X.trace.re := by
  change (∑ i : probeOutcome A,∑ j : probeOutcome B,traceProbe X (kronRight (localProbeEffect i) (localProbeEffect j)))=_
  simp_rw [←map_sum,localProbeEffect_sum]
  change traceProbe X (∑ i : probeOutcome A,kronLeft 1 (localProbeEffect i))=_
  rw [←map_sum,localProbeEffect_sum]
  change (((1:MA)⊗ₖ(1:MB))*X).trace.re=_
  rw [Matrix.one_kronecker_one,one_mul]

theorem productProbeLaw_span_zero (X : C) (h : ∀ i j,productProbeLaw X i j=0)
    (p : probeTag A) (q : probeTag B) :
    traceProbe X (localHermProbe p⊗ₖlocalHermProbe q)=0 := by
  have right (i : probeOutcome A) :
      (traceProbe X) (kronRight (localProbeEffect i) (localHermProbe q))=0 := by
    have eq : localHermProbe q =
        (Fintype.card (probeTag B):ℝ) • (localProbeEffect (q,true)-localProbeEffect (q,false)) :=
      localHermProbe_from_effect_pair q
    rw [eq,map_smul,map_smul,map_sub,map_sub]
    change (Fintype.card (probeTag B):ℝ)•(productProbeLaw X i (q,true)-productProbeLaw X i (q,false))=_
    simp [h]
  have ep : localHermProbe p =
      (Fintype.card (probeTag A):ℝ) • (localProbeEffect (p,true)-localProbeEffect (p,false)) :=
    localHermProbe_from_effect_pair p
  change (traceProbe X) (kronLeft (localHermProbe q) (localHermProbe p))=0
  rw [ep,map_smul,map_smul,map_sub,map_sub]
  change (Fintype.card (probeTag A):ℝ)•
    ((traceProbe X) (kronRight (localProbeEffect (p,true)) (localHermProbe q))-
      (traceProbe X) (kronRight (localProbeEffect (p,false)) (localHermProbe q)))=_
  simp [right]

theorem productProbeLaw_zero_imp_zero_hermitian (X : C) (hx : X.IsHermitian)
    (zero : ∀ i j,productProbeLaw X i j=0) : X=0 := by
  have expand :=
    (congrArg matrixHermReal (ordinary_units_expand_product X)).trans
    (matrixHermReal_sum Finset.univ _)
  rw [matrixHermReal_of_herm X hx] at expand
  have z : traceProbe X X=0 := by
    conv_lhs => arg 2; rw [expand]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro p _
    rw [matrixHermReal_cProd]
    simp only [map_add,←Complex.real_smul,map_smul]
    have h (a b : Bool) : traceProbe X
        (localHermProbe ((p.1.1,p.2.1),a)⊗ₖlocalHermProbe ((p.1.2,p.2.2),b))=0 :=
      productProbeLaw_span_zero X zero _ _
    have ff := h false false
    have tt := h true true
    have tf := h true false
    have ft := h false true
    simp [localHermProbe] at ff tt tf ft
    simp [ff,tt,tf,ft]
  have e : (X*X).trace.re=0 := z
  have k : ∑ i : A×B,∑ j : A×B,Complex.normSq (X j i)=0 := by
    rw [←show Xᴴ=X from hx] at e
    -- Replace just the left factor to expand the diagonal squared norms.
    have u : (Xᴴ*X).trace.re=0 := by simpa only [show Xᴴ=X from hx] using z
    simpa [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
      Complex.star_def,mul_comm,Complex.mul_conj] using u
  ext i j
  have v(i j : A×B) : Complex.normSq (X i j)≤0 := by
    rw [←k]
    exact (Finset.single_le_sum (f:=fun t=>Complex.normSq (X t j))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f:=fun s=>∑ t,Complex.normSq (X t s))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)) (Finset.mem_univ j))
  exact Complex.normSq_eq_zero.mp (le_antisymm (v i j) (Complex.normSq_nonneg _))

theorem productProbeLaw_injective_hermitian (X Y : C) (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (eq : ∀ p q, productProbeLaw X p q=productProbeLaw Y p q) : X=Y := by
  apply sub_eq_zero.mp
  apply productProbeLaw_zero_imp_zero_hermitian _ (hx.sub hy)
  intro i j
  unfold productProbeLaw at eq ⊢
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,eq i j,sub_self]

#print axioms productProbeLaw_injective_hermitian
end
end LeanSuite.PPTSlot
