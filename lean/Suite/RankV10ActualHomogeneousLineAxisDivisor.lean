import Suite.RankV10HomogeneousFactor
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring
import Suite.RankV10ActualHomogeneousChart
import Suite.RankV10ActualSaturatedLineAxisDivisor
import Suite.RankV10GradedCofactorMaps
namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000
open scoped Polynomial
open MvPolynomial
theorem homogeneous_eval₂_scaled {σ S : Type*} [CommRing S]
    (f : MvPolynomial σ ℂ) {n : ℕ} (hf : f.IsHomogeneous n)
    (c : ℂ →+* S) (u : σ → S) (t : S) :
    eval₂Hom c (fun i => t*u i) f=t^n*eval₂Hom c u f := by
  let E := eval₂Hom c u
  let P := Polynomial.eval₂RingHom E t
  have he : P.comp (scaleAllPolyVars σ ℂ) = eval₂Hom c (fun i => t*u i) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [P,E,scaleAllPolyVars,RingHom.comp_apply]
    · intro i
      simp [P,E,scaleAllPolyVars,RingHom.comp_apply]
      exact mul_comm _ _
  have H := congrArg P ((isHomogeneous_iff_scale_all_variables _ _).mp hf)
  change (P.comp (scaleAllPolyVars σ ℂ)) f=P (Polynomial.X^n*Polynomial.C f) at H
  rw [he,map_mul,map_pow] at H
  simpa [P,E] using H
#print axioms homogeneous_eval₂_scaled
/-- Passing from a nonvertical affine chart to the literal homogeneous
line factor is legitimate for each homogeneous cofactor, including
cofactors whose affine degree dropped. -/
theorem homogeneous_graph_factor_from_chart_zero
    (a b : ℂ) (f : MvPolynomial (Option (Fin 2)) ℂ) {n : ℕ} (hf : f.IsHomogeneous n)
    (hz : eval₂Hom Polynomial.C
      (Option.elim' 1 ![Polynomial.X,Polynomial.C a+Polynomial.X*Polynomial.C b]) f=0) :
    (X (some (1:Fin 2))-(C a*X none+C b*X (some (0:Fin 2)))) ∣ f := by
  classical
  let R := MvPolynomial (Fin 2) ℂ
  let K := FractionRing R
  let j : R →+* K := algebraMap R K
  let c : ℂ →+* K := j.comp C
  let x : K := j (X 0)
  let y : K := j (X 1)
  let F : MvPolynomial (Option (Fin 2)) ℂ →+* R := eval₂Hom C (Option.elim' (X 0) ![X 1,C a*X 0+C b*X 1])
  have hx : x ≠ 0 := by
    simpa [x,j] using (IsFractionRing.injective R K).ne (X_ne_zero (R:=ℂ) (0:Fin 2))
  let T := y/x
  let A : MvPolynomial (Option (Fin 2)) ℂ →+* ℂ[X] :=
    eval₂Hom Polynomial.C (Option.elim' 1 ![Polynomial.X,Polynomial.C a+Polynomial.X*Polynomial.C b])
  have hcomp : (Polynomial.eval₂RingHom c T).comp A = eval₂Hom c (Option.elim' 1 ![T,c a+T*c b]) := by
    apply MvPolynomial.ringHom_ext
    · intro d
      simp [A,RingHom.comp_apply]
    · intro i
      cases i with
      | none => simp [A,RingHom.comp_apply]
      | some i =>
        fin_cases i <;> simp [A,RingHom.comp_apply]
        exact mul_comm _ _
  have hz' : eval₂Hom c (Option.elim' 1 ![T,c a+T*c b]) f=0 := by
    rw [←hcomp,RingHom.comp_apply,show A f=0 from hz,map_zero]
  have hcomp' : j.comp F = eval₂Hom c (fun i : Option (Fin 2) => x*((Option.elim' 1 ![T,c a+T*c b]) : Option (Fin 2) → K) i) := by
    apply MvPolynomial.ringHom_ext
    · intro d
      simp [F,c,RingHom.comp_apply]
    · intro i
      cases i with
      | none => simp [F,x,RingHom.comp_apply]
      | some i =>
        fin_cases i
        · simp [F,T,x,y,RingHom.comp_apply]
          change y = x*(y/x)
          field_simp [hx]
        · simp [F,T,x,y,c,RingHom.comp_apply]
          change c a*x+c b*y=x*(c a + y/x*c b)
          field_simp [hx]
          ring
  have hf' : F f=0 := by
    apply IsFractionRing.injective R K
    rw [map_zero,←show (j.comp F) f=j (F f) from rfl,hcomp',
      homogeneous_eval₂_scaled f hf c _ x,hz',mul_zero]
  let L : MvPolynomial (Option (Fin 2)) ℂ := X (some (1:Fin 2))-(C a*X none+C b*X (some (0:Fin 2)))
  let I : Ideal (MvPolynomial (Option (Fin 2)) ℂ) := Ideal.span {L}
  let Q := Ideal.Quotient.mk I
  let S : R →+* MvPolynomial (Option (Fin 2)) ℂ ⧸ I :=
    eval₂Hom (Q.comp C) ![Q (X none),Q (X (some 0))]
  have hL : Q L=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hq : Q (X (some 1))=Q (C a)*Q (X none)+Q (C b)*Q (X (some 0)) := by
    simpa [L,map_sub,map_add,map_mul,sub_eq_zero] using hL
  have hSC (d : ℂ) : S (C d) = Q (C d) := MvPolynomial.eval₂Hom_C _ _ _
  have hSX (i : Fin 2) : S (X i) = (![Q (X none),Q (X (some 0))] : Fin 2 → _) i :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hQ : S.comp F = Q := by
    apply MvPolynomial.ringHom_ext
    · intro d
      simpa only [F,RingHom.comp_apply,MvPolynomial.eval₂Hom_C] using hSC d
    · intro i
      cases i with
      | none => simp [F,RingHom.comp_apply,hSX]
      | some i =>
        fin_cases i
        · simp [F,RingHom.comp_apply,hSX]
        · simpa [F,RingHom.comp_apply,hSX,hSC] using hq.symm
  have hzero : Q f=0 := by rw [←hQ,RingHom.comp_apply,hf',map_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
#print axioms homogeneous_graph_factor_from_chart_zero
theorem actual_homogeneous_chart_cofactor_has_degree
    {B F : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    {n : ℕ} (e : Basis (Fin n) ℂ B) (f : Basis (Fin (n+1)) ℂ F)
    (T U V : B →ₗ[ℂ] F) (i : Fin (n+1)) :
    (signedTallMaximalMinors (chartHomogeneousPencil e f T U V) i).IsHomogeneous n := by
  classical
  have hs : ((-1 : MvPolynomial (Option (Fin 2)) ℂ)^(i:ℕ)).IsHomogeneous 0 := by
    simpa only [map_pow,map_neg,map_one] using
      (MvPolynomial.isHomogeneous_C (σ := Option (Fin 2)) ((-1:ℂ)^(i:ℕ)))
  have hD := determinant_of_homogeneous_linear_forms
    ((chartHomogeneousPencil e f T U V).submatrix i.succAbove id)
    (fun j k => chart_homogeneous_pencil_degree e f T U V (i.succAbove j) k)
  simpa only [signedTallMaximalMinors,zero_add] using hs.mul hD

/-- Actual saturated line divisibility in the original homogeneous
pencil, independent of degree loss in its chosen affine chart. -/
theorem actual_homogeneous_chart_saturated_line_divides_axis_cofactor
    {B F J : Type*} [Fintype J] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup F] [Module ℂ F] {n : ℕ}
    (e : Basis (Fin n) ℂ B) (f : Basis (Fin (n+1)) ℂ F)
    (T U V : B →ₗ[ℂ] F) (a b : ℂ) (t : J → ℂ) (ht : Function.Injective t)
    (i : Fin (n+1))
    (hsat : n ≤ ∑ j, Module.finrank ℂ (LinearMap.ker
      ((affineCoordinatePencil e f T U V).map
        (MvPolynomial.eval (![0,a]+t j • ![1,b]))).mulVecLin))
    (haxis : ∃ j, Pi.single i (1:ℂ) ∈ LinearMap.range
      ((affineCoordinatePencil e f T U V).map
        (MvPolynomial.eval (![0,a]+t j • ![1,b]))).mulVecLin) :
    (X (some (1:Fin 2))-(C a*X none+C b*X (some (0:Fin 2)))) ∣
        signedTallMaximalMinors (chartHomogeneousPencil e f T U V) i := by
  classical
  let A := chartHomogeneousPencil e f T U V
  let D := affineCoordinatePencil e f T U V
  have hA : dehomAtOne (signedTallMaximalMinors A i)=signedTallMaximalMinors D i := by
    simp only [signedTallMaximalMinors,map_mul,map_pow,map_neg,map_one,RingHom.map_det]
    change (-1 : MvPolynomial (Fin 2) ℂ)^(i:ℕ) *
      ((A.map dehomAtOne).submatrix i.succAbove id).det=_
    rw [show A.map dehomAtOne=D from chart_homogeneous_pencil_dehomogenizes e f T U V]
  let R := restrictAffineLinePolynomial ![0,a] ![1,b]
  have hR : R.comp dehomAtOne = eval₂Hom Polynomial.C
      (Option.elim' 1 ![Polynomial.X,Polynomial.C a+Polynomial.X*Polynomial.C b]) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [R,dehomAtOne,restrictAffineLinePolynomial,RingHom.comp_apply]
    · intro j
      cases j with
      | none => simp [R,dehomAtOne,restrictAffineLinePolynomial,RingHom.comp_apply]
      | some j =>
        fin_cases j <;> simp [R,dehomAtOne,restrictAffineLinePolynomial,RingHom.comp_apply]
  obtain ⟨p,hp⟩ := actual_affine_coordinate_saturated_line_divides_axis_cofactor e f T U V a b t ht i hsat haxis
  apply homogeneous_graph_factor_from_chart_zero a b _
    (actual_homogeneous_chart_cofactor_has_degree e f T U V i)
  rw [←hR,RingHom.comp_apply,hA,show signedTallMaximalMinors D i=_ from hp,map_mul]
  simp [R,restrictAffineLinePolynomial]
#print axioms actual_homogeneous_chart_cofactor_has_degree
#print axioms actual_homogeneous_chart_saturated_line_divides_axis_cofactor
end PPTRank
