import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.Basic
namespace PPTRank
open scoped BigOperators

abbrev SignedLaurentRing (W R : Type*) [CommRing R] := AddMonoidAlgebra R (W→ℤ)

def polynomialExponentAsSigned {W : Type*} : (W→₀ℕ)→+(W→ℤ) where
  toFun a i := a i
  map_zero' := by funext i; rfl
  map_add' a b := by funext i; simp

noncomputable def polynomialToSignedLaurent {W R : Type*} [CommRing R] :
    MvPolynomial W R→+*SignedLaurentRing W R :=
  AddMonoidAlgebra.mapDomainRingHom R polynomialExponentAsSigned

theorem polynomialToSignedLaurent_injective {W R : Type*} [CommRing R] :
    Function.Injective (polynomialToSignedLaurent (W:=W) (R:=R)) := by
  apply Finsupp.mapDomain_injective
  intro a b h
  ext i
  have H : ((a i:ℕ):ℤ)=((b i:ℕ):ℤ) := congrFun h i
  exact_mod_cast H

/-- Exponents may be negative only in the genuinely inverted variables. -/
def partialLaurentProperty {W R : Type*} [CommRing R]
    (U : Set W) (f : SignedLaurentRing W R) : Prop :=
  ∀ a∈f.support,∀ i,i∉U→0≤a i

noncomputable def partialLaurentSubalgebra {W R : Type*} [CommRing R]
    (U : Set W) : Subalgebra R (SignedLaurentRing W R) := by
  classical
  refine
    { carrier := {f | partialLaurentProperty U f}
      algebraMap_mem' := ?hA
      add_mem' := ?hAdd
      mul_mem' := ?hMul }
  case hA =>
    intro r a ha i hi
    change a∈(AddMonoidAlgebra.single (0:W→ℤ) r).support at ha
    have H : a=0 := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
    subst a
    simp
  case hAdd =>
    intro f g hf hg a ha i hi
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with ha|ha
    · exact hf a ha i hi
    · exact hg a ha i hi
  case hMul =>
    intro f g hf hg a ha i hi
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul f g ha)
    exact add_nonneg (hf b hb i hi) (hg c hc i hi)

theorem polynomialToSignedLaurent_support_all_nonnegative
    {W R : Type*} [CommRing R] (f : MvPolynomial W R) :
    ∀ a∈(polynomialToSignedLaurent f).support,∀ i,0≤a i := by
  classical
  intro a ha i
  change a∈(Finsupp.mapDomain (polynomialExponentAsSigned (W:=W)) f).support at ha
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg _

noncomputable def polynomialToPartialLaurent {W R : Type*} [CommRing R]
    (U : Set W) : MvPolynomial W R→+*partialLaurentSubalgebra U (R:=R) :=
  RingHom.codRestrict polynomialToSignedLaurent _ fun f a ha i _ =>
    polynomialToSignedLaurent_support_all_nonnegative f a ha i

/-- A Laurent polynomial with all exponents nonnegative really is a
polynomial; construction is a finitely supported inverse, not an axiom. -/
theorem signed_laurent_with_no_negative_exponents_is_polynomial
    {W R : Type*} [Finite W] [CommRing R] (f : SignedLaurentRing W R)
    (hf : ∀ a∈f.support,∀ i,0≤a i) :
    ∃ p : MvPolynomial W R,polynomialToSignedLaurent p=f := by
  classical
  let toNat (a : W→ℤ) : W→₀ℕ := Finsupp.equivFunOnFinite.symm fun i => (a i).toNat
  refine ⟨Finsupp.mapDomain toNat f,?_⟩
  change Finsupp.mapDomain polynomialExponentAsSigned (Finsupp.mapDomain toNat f)=f
  rw [←Finsupp.mapDomain_comp]
  conv_rhs => rw [←Finsupp.mapDomain_id (v:=f)]
  apply Finsupp.mapDomain_congr
  intro a ha
  funext i
  change (((a i).toNat:ℕ):ℤ)=a i
  exact Int.toNat_of_nonneg (hf a ha i)

/-- Denominator monomials using only the chosen affine chart inversions. -/
noncomputable def selectedLaurentDenominators {W R : Type*} [CommRing R]
    (U : Set W) : Submonoid (MvPolynomial W R) where
  carrier := {f | ∃ a : W→₀ℕ,(∀ i,i∉U→a i=0) ∧ f=MvPolynomial.monomial a 1}
  one_mem' := ⟨0,(fun _ _ => rfl),by rw [MvPolynomial.monomial_zero',map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨a+b,fun i hi => ?_,?_⟩
    · rw [Finsupp.add_apply,ha i hi,hb i hi,add_zero]
    · rw [MvPolynomial.monomial_mul,one_mul]

theorem polynomial_to_signed_laurent_monomial {W R : Type*} [CommRing R]
    (a : W→₀ℕ) (r : R) :
    polynomialToSignedLaurent (MvPolynomial.monomial a r)=
      AddMonoidAlgebra.single (polynomialExponentAsSigned a) r := by
  exact Finsupp.mapDomain_single

/-- Actual affine Laurent charts are localizations at the selected
coordinate monomials. The proof clears denominators with an explicit
finite exponent dominating each negative support. -/
noncomputable def actualPartialLaurentLocalization
    {W R : Type*} [Fintype W] [CommRing R] (U : Set W) :
    letI : Algebra (MvPolynomial W R) (partialLaurentSubalgebra U (R:=R)) :=
      (polynomialToPartialLaurent (R:=R) U).toAlgebra
    IsLocalization (selectedLaurentDenominators (R:=R) U) (partialLaurentSubalgebra U (R:=R)) := by
  classical
  let S := partialLaurentSubalgebra U (R:=R)
  let M := selectedLaurentDenominators (R:=R) U
  let f := polynomialToPartialLaurent (R:=R) U
  letI : Algebra (MvPolynomial W R) S := f.toAlgebra
  change IsLocalization M S
  refine ⟨?_,?_,?_⟩
  · rintro ⟨r,⟨a,ha,rfl⟩⟩
    let B : SignedLaurentRing W R := AddMonoidAlgebra.single (-(polynomialExponentAsSigned a)) 1
    have hB : partialLaurentProperty U B := by
      intro b hb i hi
      have H : b= -(polynomialExponentAsSigned a) :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
      rw [H]
      change 0≤-((a i:ℕ):ℤ)
      rw [ha i hi]
      simp
    have HF : ((algebraMap (MvPolynomial W R) S (MvPolynomial.monomial a 1) : S) :
        SignedLaurentRing W R) = AddMonoidAlgebra.single (polynomialExponentAsSigned a) 1 :=
      polynomial_to_signed_laurent_monomial a 1
    refine isUnit_of_mul_eq_one _ (⟨B,hB⟩:S) ?_
    apply Subtype.ext
    change ((algebraMap (MvPolynomial W R) S (MvPolynomial.monomial a 1) : S) :
        SignedLaurentRing W R)*B=1
    rw [HF]
    simp [B,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.one_def]
  · intro z
    let D (i : W) : ℕ := ∑ a∈(z:SignedLaurentRing W R).support,(-a i).toNat
    let A : W→₀ℕ := Finsupp.equivFunOnFinite.symm D
    have hA (i : W) : A i=D i := rfl
    have hAU (i : W) (hi : i∉U) : A i=0 := by
      rw [hA]
      unfold D
      apply Finset.sum_eq_zero
      intro a ha
      have hz : partialLaurentProperty U (z:SignedLaurentRing W R) := z.2
      have h := hz a ha i hi
      omega
    let Q := MvPolynomial.monomial A (1:R)
    have hQ : Q∈M := ⟨A,hAU,rfl⟩
    let g := (z:SignedLaurentRing W R)*AddMonoidAlgebra.single (polynomialExponentAsSigned A) 1
    have hg : ∀ a∈g.support,∀ i,0≤a i := by
      intro a ha i
      obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul _ _ ha)
      have hC : c=polynomialExponentAsSigned A :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hc)
      rw [hC]
      change 0≤b i+(A i:ℤ)
      have H : (-b i).toNat≤A i := by
        rw [hA]
        change (-b i).toNat≤∑ a∈(z:SignedLaurentRing W R).support,(-a i).toNat
        exact Finset.single_le_sum (f:=fun a => (-a i).toNat) (fun _ _ => Nat.zero_le _) hb
      omega
    obtain ⟨p,hp⟩ := signed_laurent_with_no_negative_exponents_is_polynomial g hg
    refine ⟨(p,⟨Q,hQ⟩),?_⟩
    apply Subtype.ext
    symm
    have hQ' : ((algebraMap (MvPolynomial W R) S Q : S):SignedLaurentRing W R)=
        AddMonoidAlgebra.single (polynomialExponentAsSigned A) 1 :=
      polynomial_to_signed_laurent_monomial A 1
    change polynomialToSignedLaurent p=(z:SignedLaurentRing W R)*↑(algebraMap (MvPolynomial W R) S Q)
    rw [hQ']
    exact hp
  · intro x y h
    have H : polynomialToSignedLaurent x=polynomialToSignedLaurent y := congrArg Subtype.val h
    have E := polynomialToSignedLaurent_injective H
    exact ⟨1,by rw [E]⟩

#print axioms actualPartialLaurentLocalization
end PPTRank
