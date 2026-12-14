import Suite.PPTV24SiteSubsetMarginals
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL)
noncomputable section
variable {I A R : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
 [Fintype R] [DecidableEq R]
local notation "H" => Matrix (R×(I→A)) (R×(I→A)) ℂ

def siteSubsetInsideEquiv (S T : Finset I) (st : S⊆T) :
    {i : {j // j∈T} // i.1∈S} ≃ {i // i∈S} where
  toFun i := ⟨i.1.1,i.2⟩
  invFun i := ⟨⟨i.1,st i.2⟩,i.2⟩
  left_inv := fun _=>rfl
  right_inv := fun _=>rfl

def siteSubsetNestedRetained (S T : Finset I) (st : S⊆T) :
    ({i // i∈T}→A) ≃ (({i // i∈S}→A) × ({i : {j // j∈T} // i.1∉S}→A)) :=
  (Equiv.piEquivPiSubtypeProd (fun i : {j // j∈T} => i.1∈S) (fun _=>A)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (siteSubsetInsideEquiv S T st) (Equiv.refl A)) (Equiv.refl _))

def siteSubsetOutsideEquiv (S T : Finset I) (st : S⊆T) :
    {i : {j // j∉S} // i.1∉T} ≃ {i // i∉T} where
  toFun i := ⟨i.1.1,i.2⟩
  invFun i := ⟨⟨i.1,fun h=>i.2 (st h)⟩,i.2⟩
  left_inv := fun _=>rfl
  right_inv := fun _=>rfl

def siteSubsetMiddleEquiv (S T : Finset I) :
    {i : {j // j∉S} // i.1∈T} ≃ {i : {j // j∈T} // i.1∉S} where
  toFun i := ⟨⟨i.1.1,i.2⟩,i.1.2⟩
  invFun i := ⟨⟨i.1.1,i.2⟩,i.1.2⟩
  left_inv := fun _=>rfl
  right_inv := fun _=>rfl

def siteSubsetNestedComplement (S T : Finset I) (st : S⊆T) :
    ({i // i∉S}→A) ≃ (({i : {j // j∈T} // i.1∉S}→A) × ({i // i∉T}→A)) :=
  (Equiv.piEquivPiSubtypeProd (fun i : {j // j∉S} => i.1∈T) (fun _=>A)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (siteSubsetMiddleEquiv S T) (Equiv.refl A))
      (Equiv.arrowCongr (siteSubsetOutsideEquiv S T st) (Equiv.refl A)))

theorem siteSubsetNested_merge (S T : Finset I) (st : S⊆T)
    (f : {i // i∈S}→A) (g : {i : {j // j∈T} // i.1∉S}→A) (h : {i // i∉T}→A) :
    (siteSplit S).symm (f,(siteSubsetNestedComplement S T st).symm (g,h)) =
      (siteSplit T).symm ((siteSubsetNestedRetained S T st).symm (f,g),h) := by
  ext i
  by_cases a : i∈S
  · have b := st a
    simp [siteSplit,siteSubsetNestedComplement,siteSubsetNestedRetained,siteSubsetInsideEquiv,
      siteSubsetMiddleEquiv,siteSubsetOutsideEquiv,a,b,Equiv.arrowCongr]
  · by_cases b : i∈T <;>
      simp [siteSplit,siteSubsetNestedComplement,siteSubsetNestedRetained,siteSubsetInsideEquiv,
        siteSubsetMiddleEquiv,siteSubsetOutsideEquiv,a,b,Equiv.arrowCongr]

def siteSubsetNestedRef (S T : Finset I) (st : S⊆T) :
    (R×({i // i∈T}→A)) ≃ ((R×({i // i∈S}→A))×({i : {j // j∈T} // i.1∉S}→A)) :=
  (Equiv.prodCongr (Equiv.refl R) (siteSubsetNestedRetained S T st)).trans (Equiv.prodAssoc _ _ _).symm

theorem siteSubsetNested_trace (S T : Finset I) (st : S⊆T) (X : H) :
    marginalL ((siteSubsetMatrix T X).submatrix (siteSubsetNestedRef S T st).symm
      (siteSubsetNestedRef S T st).symm)=siteSubsetMatrix S X := by
  ext p q
  obtain ⟨r,f⟩ := p
  obtain ⟨s,f'⟩ := q
  let K := (siteSubsetNestedComplement (A:=A) S T st)
  let F := fun h : {i // i∉S}→A =>
    X (r,(siteSplit S).symm (f,h)) (s,(siteSplit S).symm (f',h))
  change (∑ g,∑ h, X (r,(siteSplit T).symm ((siteSubsetNestedRetained S T st).symm (f,g),h))
          (s,(siteSplit T).symm ((siteSubsetNestedRetained S T st).symm (f',g),h)))=∑ h,F h
  simp_rw [←siteSubsetNested_merge S T st]
  change (∑ g,∑ h,F (K.symm (g,h)))=∑ h,F h
  exact (Fintype.sum_prod_type (fun v=>F (K.symm v))).symm.trans (Equiv.sum_comp K.symm F)

#print axioms siteSubsetNested_trace
end
end LeanSuite.PPTSlot
