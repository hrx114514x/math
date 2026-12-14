import Suite.RankV10SegreKoszulActualLeadingConditionalSpanning
import Suite.RankV10CriticalHyperplaneAdaptedBasis
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace PPTRank
open scoped BigOperators

/-- Canonical finite Laurent equation list of the original crossed-Gram
product vanishing problem, in any chosen actual bases. -/
noncomputable def criticalSegreLaurentEquationList
    {I J K A B E : Type*} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup E] [Module ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (e : Basis K ℂ E) :
    K→SegreLaurentRing I J ℂ := by
  letI : DecidableEq I := LinearOrder.toDecidableEq
  letI : DecidableEq J := LinearOrder.toDecidableEq
  exact fun k => segreCoordinateBilinearSection (fun i j => e.repr (C (a i) (b j)) k)

set_option maxHeartbeats 300000 in
def CriticalSegreAffineLeadingCertificates
    {A B E : Type}
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [AddCommGroup E] [Module ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) : Prop :=
      ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      [LinearOrder I] [LinearOrder J] [LinearOrder K]
      (a : Basis I ℂ A) (b : Basis J ℂ B) (e : Basis K ℂ E) (i₀ : I),
      (∀ x y,y≠0→C x y=0→a.repr x i₀=0) →
      SegreAffineLeadingPatchPrimitiveCertificate (criticalSegreLaurentEquationList C a b e)
          (segreFirstCoordinate i₀) 0 ∧
      SegreAffineLeadingPatchPrimitiveCertificate (criticalSegreLaurentEquationList C a b e)
          1 (Fintype.card J+1)

set_option maxHeartbeats 300000 in
/-- Literal source spanning conclusion once the two precise affine
patch primitive properties are produced. The first-coordinate
hyperplane is chosen from the actual dual annihilator; the equations
are exactly the given crossed-Gram bilinear map. -/
theorem actual_critical_first_zero_directions_span_from_chart_certificates
    {A B E : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E)
    (hb : 0<Module.finrank ℂ B)
    (critical : Module.finrank ℂ E+2=Module.finrank ℂ A+Module.finrank ℂ B)
    (certificates : CriticalSegreAffineLeadingCertificates C) :
    Submodule.span ℂ {x : A | ∃ y : B,y≠0 ∧ C x y=0}=⊤ := by
  classical
  let S := Submodule.span ℂ {x : A | ∃ y : B,y≠0 ∧ C x y=0}
  apply Classical.byContradiction
  intro hS
  change S≠⊤ at hS
  have hD : S.dualAnnihilator≠⊥ := fun H => hS (Submodule.dualAnnihilator_eq_bot_iff.mp H)
  obtain ⟨l,hl,hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  have hVan (x y) (hy : y≠0) (hxy : C x y=0) : l x=0 :=
    (Submodule.mem_dualAnnihilator (W:=S) l).mp hl x (Submodule.subset_span ⟨y,hy,hxy⟩)
  obtain ⟨a,ha⟩ := critical_hyperplane_has_literal_coordinate_basis l hl0
  let I := PUnit⊕Fin (Module.finrank ℂ (LinearMap.ker l))
  let J := Fin (Module.finrank ℂ B)
  let K := Fin (Module.finrank ℂ E)
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let b : Basis J ℂ B := Module.finBasis ℂ B
  let e : Basis K ℂ E := Module.finBasis ℂ E
  let i₀ : I := Sum.inl PUnit.unit
  letI : Nonempty I := ⟨i₀⟩
  letI : Nonempty J := ⟨⟨0,hb⟩⟩
  have hA := Module.finrank_eq_card_basis a
  have hB := Module.finrank_eq_card_basis b
  have hE := Module.finrank_eq_card_basis e
  have hDim : Fintype.card K=Fintype.card I+Fintype.card J-2 := by
    change Module.finrank ℂ A=Fintype.card I at hA
    omega
  unfold CriticalSegreAffineLeadingCertificates at certificates
  obtain ⟨ann,exactness⟩ := certificates (I:=I) (J:=J) (K:=K) a b e i₀
    (fun x y hy hxy => (ha x).trans (hVan x y hy hxy))
  let w : K→SegreLaurentRing I J ℂ := criticalSegreLaurentEquationList C a b e
  change SegreAffineLeadingPatchPrimitiveCertificate w
    (@segreFirstCoordinate I J ℂ (LinearOrder.toDecidableEq) _ i₀) 0 at ann
  change SegreAffineLeadingPatchPrimitiveCertificate w 1 (Fintype.card J+1) at exactness
  have hw (k : K) : ∀ q∈(w k).support,
      (∀ z,0≤q.1 z) ∧ (∀ z,0≤q.2 z) ∧ (∑ z,q.1 z)=1 ∧ (∑ z,q.2 z)=1 := by
    dsimp only [w,criticalSegreLaurentEquationList]
    exact @segre_laurent_bilinear_section_nonnegative_bidegree I J ℂ
      inferInstance inferInstance (LinearOrder.toDecidableEq) (LinearOrder.toDecidableEq)
      inferInstance (fun i j => e.repr (C (a i) (b j)) k)
  let f := @actual_segre_koszul_global_contradiction_from_leading_affine_primitives
    I J K ℂ inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance hDim w hw i₀
  apply f
  · exact ann
  · exact exactness

#print axioms actual_critical_first_zero_directions_span_from_chart_certificates
end PPTRank
