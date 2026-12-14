import Suite.RankV10AxisCofactorAlgebra
import Suite.RankV10ActualHomogeneousChart
import Suite.RankV10ActualHomogeneousLineAxisDivisor
namespace PPTRank
set_option maxHeartbeats 3500000
open MvPolynomial
open scoped Matrix Polynomial BigOperators
theorem chart_graph_linear_factor (a b : ℂ) :
    (X (some (1 : Fin 2)) - (C a*X none+C b*X (some (0:Fin 2))) :
      MvPolynomial (Option (Fin 2)) ℂ).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_X (R:=ℂ) (some (1 : Fin 2))).sub
    (((MvPolynomial.isHomogeneous_X (R:=ℂ) (none : Option (Fin 2))).C_mul a).add
      ((MvPolynomial.isHomogeneous_X (R:=ℂ) (some (0 : Fin 2))).C_mul b))

theorem chart_graph_linear_factor_ne_zero (a b : ℂ) :
    (X (some (1 : Fin 2)) - (C a*X none+C b*X (some (0:Fin 2))) :
      MvPolynomial (Option (Fin 2)) ℂ) ≠0 := by
  intro h
  have H := congrArg (MvPolynomial.eval (Option.elim' (0:ℂ) ![0,1])) h
  simpa using H

theorem homogeneous_linear_factor_quotient_constant {σ : Type*}
    (p q : MvPolynomial σ ℂ) (hp : p.IsHomogeneous 1) (hq : q.IsHomogeneous 1)
    (hd : p∣q) : ∃ c : ℂ, q=p*C c := by
  by_cases hn : q=0
  · exact ⟨0,by simp [hn]⟩
  obtain ⟨r,hr⟩ := hd
  have hn' : p*r≠0 := hr ▸ hn
  obtain ⟨k,hk⟩ := homogeneous_of_dvd_nonzero_homogeneous hn hq
    (show r∣q from ⟨p,hr.trans (mul_comm p r)⟩)
  have H := (hp.mul hk).totalDegree hn'
  rw [←hr,hq.totalDegree hn] at H
  have h0 : k=0 := by omega
  subst k
  have H := congrArg (Polynomial.evalRingHom 0) ((isHomogeneous_iff_scale_all_variables _ _).mp hk)
  change Polynomial.eval 0 (scaleAllPolyVars σ ℂ r)=Polynomial.eval 0
    (Polynomial.X^0*Polynomial.C r) at H
  rw [pow_zero,one_mul,Polynomial.eval_C] at H
  change ((Polynomial.evalRingHom 0).comp (scaleAllPolyVars σ ℂ)) r=r at H
  rw [scaleAllPolyVars_at_zero] at H
  exact ⟨MvPolynomial.constantCoeff r,hr.trans (congrArg (p*·) H.symm)⟩
#print axioms chart_graph_linear_factor
#print axioms chart_graph_linear_factor_ne_zero
#print axioms homogeneous_linear_factor_quotient_constant
theorem distinct_graph_chart_line_factors_not_divide (a b c d : ℂ)
    (h : (a,b)≠(c,d)) :
    ¬ (X (some (1 : Fin 2))-(C a*X none+C b*X (some (0:Fin 2))) :
      MvPolynomial (Option (Fin 2)) ℂ) ∣
      (X (some (1 : Fin 2))-(C c*X none+C d*X (some (0:Fin 2)))) := by
  classical
  apply distinct_linear_zero_loci_exclude_divisibility
  by_cases ha : a=c
  · have hb : b≠d := fun H => h (Prod.ext ha H)
    refine ⟨Option.elim' 1 ![1,a+b],by simp,?_⟩
    simpa [ha,sub_eq_zero] using hb
  · refine ⟨Option.elim' 1 ![0,a],by simp,?_⟩
    simpa [sub_eq_zero] using ha
#print axioms distinct_graph_chart_line_factors_not_divide
/-- The literal source polynomial contradiction after commuting-axis
saturation. It produces an actual product of two coordinate factors for one
pencil row, with no assumed factorization or cofactor degree premise. -/
theorem actual_saturated_commuting_chart_forces_product_pencil_row
    {B F : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    {n : ℕ} (e : Basis (Fin n) ℂ B) (f : Basis (Fin (n+1)) ℂ F)
    (T U V : B →ₗ[ℂ] F) (a b : Fin (n+1) → ℂ)
    (J : Fin (n+1) → Type*) [∀ i, Fintype (J i)] (t : ∀ i, J i → ℂ)
    (ht : ∀ i, Function.Injective (t i))
    (hDistinct : Function.Injective (fun i => (a i,b i)))
    (hsat : ∀ i, n ≤ ∑ j : J i, Module.finrank ℂ (LinearMap.ker
      ((affineCoordinatePencil e f T U V).map
        (MvPolynomial.eval (![0,a i]+t i j • ![1,b i]))).mulVecLin))
    (haxis : ∀ i k, i≠k → ∃ j : J i, Pi.single k (1:ℂ) ∈ LinearMap.range
      ((affineCoordinatePencil e f T U V).map
        (MvPolynomial.eval (![0,a i]+t i j • ![1,b i]))).mulVecLin)
    (z₀ : Option (Fin 2) → ℂ)
    (hinj : Function.Injective (z₀ none • T + z₀ (some 0) • U + z₀ (some 1) • V)) :
    ∃ i : Fin (n+1), ∃ c : Fin n → ℂ,
      ∀ (z : Option (Fin 2) → ℂ) (j : Fin n),
      LinearMap.toMatrix e f (z none • T + z (some 0) • U + z (some 1) • V) i j =
        (z (some 1) - (a i*z none+b i*z (some 0))) * c j := by
  classical
  let A := chartHomogeneousPencil e f T U V
  let L (i : Fin (n+1)) : MvPolynomial (Option (Fin 2)) ℂ :=
    X (some (1:Fin 2))-(C (a i)*X none+C (b i)*X (some (0:Fin 2)))
  have hLinear (i) : (L i).IsHomogeneous 1 := chart_graph_linear_factor _ _
  have hn (i) : L i≠0 := chart_graph_linear_factor_ne_zero _ _
  have hP (i) : Prime (L i) := complex_nonzero_homogeneous_one_form_prime _ (hLinear i) (hn i)
  have hPI (i) : (Ideal.span ({L i}:Set (MvPolynomial (Option (Fin 2)) ℂ))).IsPrime :=
    (Ideal.span_singleton_prime (hn i)).mpr (hP i)
  have hD (i k) (h : i≠k) : ¬ L i∣L k :=
    distinct_graph_chart_line_factors_not_divide _ _ _ _ (fun hh => h (hDistinct hh))
  have hCo (i k) (h : i≠k) : L i∣signedTallMaximalMinors A k :=
    actual_homogeneous_chart_saturated_line_divides_axis_cofactor e f T U V (a i) (b i)
      (t i) (ht i) k (hsat i) (haxis i k h)
  obtain ⟨i,hi⟩ := injective_tall_matrix_has_actual_nonzero_maximal_minor _
    (matrix_of_injective_map_injective_mulVec e f _ hinj)
  have hF : signedTallMaximalMinors A i≠0 := by
    intro hz
    have hz' := congrArg (MvPolynomial.eval z₀) hz
    simp only [signedTallMaximalMinors,map_mul,map_pow,map_neg,map_one,RingHom.map_det,map_zero] at hz'
    change (-1:ℂ)^(i:ℕ) * (((A.map (MvPolynomial.eval z₀)).submatrix i.succAbove id).det)=0 at hz'
    rw [show A.map (MvPolynomial.eval z₀)=_ from chart_homogeneous_pencil_eval e f T U V z₀] at hz'
    exact hi ((mul_eq_zero.mp hz').resolve_left (pow_ne_zero _ (by norm_num)))
  have hrow := distinct_axis_line_divisors_force_actual_pencil_row_vanish A
    (chart_homogeneous_pencil_degree e f T U V) L hP hLinear hD hPI hCo i hF
  choose c hc using fun j => homogeneous_linear_factor_quotient_constant (L i) (A i j)
    (hLinear i) (chart_homogeneous_pencil_degree e f T U V i j) (Ideal.mem_span_singleton.mp (hrow j))
  refine ⟨i,c,?_⟩
  intro z j
  have H := congrArg (MvPolynomial.eval z) (hc j)
  have heval := congrArg (fun M : Matrix (Fin (n+1)) (Fin n) ℂ => M i j)
    (chart_homogeneous_pencil_eval e f T U V z)
  change MvPolynomial.eval z (A i j)=_ at heval
  rw [heval] at H
  simpa [L,map_mul] using H
#print axioms actual_saturated_commuting_chart_forces_product_pencil_row
end PPTRank
