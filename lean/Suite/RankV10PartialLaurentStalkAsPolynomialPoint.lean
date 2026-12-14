import Suite.RankV10PartialLaurentClosedPoints
import Mathlib.RingTheory.Localization.LocalizationLocalization
namespace PPTRank

/-- A localization at a maximal ideal of the literal affine Laurent
chart is the ordinary localization of its polynomial coordinates at
the actual closed point. -/
theorem actual_partial_laurent_stalk_is_polynomial_at_chart_point
    {W : Type*} [Fintype W]
    (U : Set W) (P : Ideal (partialLaurentSubalgebra U (R:=ℂ))) [P.IsMaximal] :
    letI : Algebra (MvPolynomial W ℂ) (Localization.AtPrime P) :=
      (RingHom.comp (algebraMap (↥(partialLaurentSubalgebra U (R:=ℂ))) (Localization.AtPrime P))
        (polynomialToPartialLaurent U)).toAlgebra
    ∃ a : W→ℂ, (∀ i∈U,a i≠0) ∧
      let Q := RingHom.ker (MvPolynomial.eval a)
      letI : Q.IsPrime := RingHom.ker_isPrime (MvPolynomial.eval a)
      IsLocalization.AtPrime (Localization.AtPrime P) Q := by
  classical
  let S := partialLaurentSubalgebra U (R:=ℂ)
  let M := selectedLaurentDenominators (R:=ℂ) U
  let f := polynomialToPartialLaurent (R:=ℂ) U
  letI : Algebra (MvPolynomial W ℂ) S := f.toAlgebra
  letI : IsLocalization M S := actualPartialLaurentLocalization U
  let T := Localization.AtPrime P
  letI : Algebra (↥S) T := inferInstanceAs (Algebra (↥(partialLaurentSubalgebra U (R:=ℂ))) (Localization.AtPrime P))
  letI : Algebra (MvPolynomial W ℂ) T := ((algebraMap S T).comp f).toAlgebra
  obtain ⟨a,ha,ev,hF,hP⟩ := actual_partial_laurent_maximal_ideal_is_chart_point U P
  refine ⟨a,ha,?_⟩
  let Q := RingHom.ker (MvPolynomial.eval a)
  letI : Q.IsPrime := RingHom.ker_isPrime (MvPolynomial.eval a)
  have hQ : P.comap f=Q := by
    rw [←hP]
    ext x
    change ev (f x)=0 ↔ MvPolynomial.eval a x=0
    have H := congrArg (fun g : MvPolynomial W ℂ→+*ℂ => g x) hF
    exact Iff.of_eq (congrArg (fun z : ℂ => z=0) H)
  let F := algebraMap (↥S) T
  have hComp (x : MvPolynomial W ℂ) : algebraMap (MvPolynomial W ℂ) T x=F (f x) := rfl
  change IsLocalization Q.primeCompl T
  have hCompIdeals : (P.comap f).primeCompl=Q.primeCompl := by
    ext a
    change a∉P.comap f ↔ a∉Q
    rw [hQ]
  rw [←hCompIdeals]
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [hComp]
    exact IsLocalization.map_units T (⟨f x,x.2⟩:P.primeCompl)
  · intro z
    obtain ⟨⟨a,d⟩,h⟩ := IsLocalization.surj P.primeCompl z
    obtain ⟨⟨r,m⟩,hr⟩ := IsLocalization.surj M a
    obtain ⟨⟨s,n⟩,hs⟩ := IsLocalization.surj M (d:↥S)
    change z*F d=F a at h
    change a*f m=f r at hr
    change (d:↥S)*f n=f s at hs
    have hm : f m∉P := fun H =>
      (show P.IsPrime from inferInstance).ne_top (Ideal.eq_top_of_isUnit_mem _ H (IsLocalization.map_units (↥S) m))
    have hn : f n∉P := fun H =>
      (show P.IsPrime from inferInstance).ne_top (Ideal.eq_top_of_isUnit_mem _ H (IsLocalization.map_units (↥S) n))
    have hS : f s∉P := by
      rw [←hs]
      exact fun H => ((show P.IsPrime from inferInstance).mem_or_mem H).elim d.2 hn
    have hden : s*(m:MvPolynomial W ℂ)∈(P.comap f).primeCompl := by
      change f (s*(m:MvPolynomial W ℂ))∉P
      rw [map_mul]
      exact fun H => ((show P.IsPrime from inferInstance).mem_or_mem H).elim hS hm
    refine ⟨(r*(n:MvPolynomial W ℂ),⟨_,hden⟩),?_⟩
    change z*F (f (s*(m:MvPolynomial W ℂ)))=F (f (r*(n:MvPolynomial W ℂ)))
    simp only [map_mul]
    rw [←hs,←hr]
    simp only [map_mul]
    calc
      _ = (z*F d)*F (f n)*F (f m) := by ring
      _ = _ := by rw [h]; ring
  · intro x y He
    have hf : Function.Injective f := fun a b h =>
      polynomialToSignedLaurent_injective (congrArg Subtype.val h)
    change F (f x)=F (f y) at He
    obtain ⟨d,hd⟩ := (IsLocalization.eq_iff_exists P.primeCompl T).mp He
    obtain ⟨⟨s,n⟩,hs⟩ := IsLocalization.surj M (d:↥S)
    change (d:↥S)*f n=f s at hs
    have hs' : s∈(P.comap f).primeCompl := by
      change f s∉P
      rw [←hs]
      intro H
      rcases (show P.IsPrime from inferInstance).mem_or_mem H with h|h
      · exact d.2 h
      · exact (show P.IsPrime from inferInstance).ne_top
          (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.map_units (↥S) n))
    refine ⟨⟨s,hs'⟩,hf ?_⟩
    simp only [map_mul]
    rw [←hs]
    calc
      _ = ((d:↥S)*f x)*f n := by ring
      _ = ((d:↥S)*f y)*f n := by rw [hd]
      _ = _ := by ring

#print axioms actual_partial_laurent_stalk_is_polynomial_at_chart_point
end PPTRank
