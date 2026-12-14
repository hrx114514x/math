import Suite.FKSSamplingExplicitBitCap
import Suite.FKSSamplingRankGrid

namespace FKS

private theorem sampling_den_div_nat_product (q : ℚ) (d : ℕ) (hd : 0<d) :
    (q/(d:ℚ)).den≤q.den*d := by
  have hEq : q/(d:ℚ)=(q.num:ℚ)/((q.den*d:ℕ):ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q,div_div]
    push_cast
    rfl
  rw [hEq]
  have H : ((q.num:ℚ)/((q.den*d:ℕ):ℚ)).den∣q.den*d := by
    have K := Rat.den_dvd q.num (((q.den*d:ℕ):ℤ))
    rw [Rat.divInt_eq_div,Int.cast_natCast] at K
    exact Int.ofNat_dvd.mp K
  exact Nat.le_of_dvd (Nat.mul_pos q.den_pos hd) H

/-- The literal fixed update scalars are inverse monomials. The
denominators used to envelop halving and normalized-price traces
therefore have polynomial log width, even with the fixed large exponent. -/
theorem sampling_reduced_parameter_den_width (n : ℕ) (hn : 2≤n) :
    let C := samplingProgressScaleRat.den
    let p := samplingProgressExponent+1
    (samplingGammaRat n).den≤C*(8*n^p) ∧
      (samplingKappaRat n/(n:ℚ)).den≤C*(2*n^p) := by
  intro C p
  let σ := samplingProgressScaleRat
  let h := samplingProgressExponent
  have hnQ : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have hLam : samplingLambdaRat n=σ/(n:ℚ)^h :=
    (eq_div_iff (pow_pos hnQ _).ne').mpr (sampling_lambda_exact_poly_scale n hn)
  have hγ : samplingGammaRat n=σ/(8*(n:ℚ)^p) := by
    unfold samplingGammaRat
    rw [hLam]
    change (σ/(n:ℚ)^h)/(8*(n:ℚ))=σ/(8*(n:ℚ)^(h+1))
    simp only [div_div]
    apply congrArg (fun z : ℚ=>σ/z)
    rw [pow_succ]
    ring
  have ha : samplingKappaRat n/(n:ℚ)=σ/(2*(n:ℚ)^p) := by
    unfold samplingKappaRat
    rw [hLam]
    change (σ/(n:ℚ)^h)/2/(n:ℚ)=σ/(2*(n:ℚ)^(h+1))
    simp only [div_div]
    apply congrArg (fun z : ℚ=>σ/z)
    rw [pow_succ]
    ring
  have hstep (k : ℕ) (hk : 0<k) :
      (σ/((k:ℚ)*(n:ℚ)^p)).den≤C*(k*n^p) := by
    have HH := sampling_den_div_nat_product σ (k*n^p) (Nat.mul_pos hk (pow_pos (by omega) _))
    push_cast at HH
    exact HH
  refine ⟨?_,?_⟩
  · rw [hγ]; exact hstep 8 (by decide)
  · rw [ha]; exact hstep 2 (by decide)

#print axioms sampling_reduced_parameter_den_width
end FKS
