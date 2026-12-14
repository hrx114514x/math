import Suite.PPTV24SiteInsertGrouping
import Suite.PPTV24StrongSubadditivity
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL marginalR)
noncomputable section
variable {I A R : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
 [Fintype R] [DecidableEq R]
local notation "H" => Matrix (R×(I→A)) (R×(I→A)) ℂ

def siteInsertTriEquiv (S T : Finset I) (st : S⊆T) (i : I) (it : i∉T) :
    (R×({j // j∈insert i T}→A)) ≃
      ((A×(R×({j // j∈S}→A)))×({j : {k // k∈T} // j.1∉S}→A)) :=
  ((siteInsertSplit T i it).trans (Equiv.prodCongr (Equiv.refl A)
    (siteSubsetNestedRef S T st))).trans (Equiv.prodAssoc _ _ _).symm

def siteInsertTriMatrix (S T : Finset I) (st : S⊆T) (i : I) (it : i∉T) (X : H) :
    Matrix ((A×(R×({j // j∈S}→A)))×({j : {k // k∈T} // j.1∉S}→A))
      ((A×(R×({j // j∈S}→A)))×({j : {k // k∈T} // j.1∉S}→A)) ℂ :=
  entropySquareReindex (siteInsertTriEquiv S T st i it) (siteSubsetMatrix (insert i T) X)

theorem siteInsert_tri_right (S T : Finset I) (st : S⊆T) (i : I) (it : i∉T) (X : H) :
    ssaYZ (siteInsertTriMatrix S T st i it X)=
      entropySquareReindex (siteSubsetNestedRef S T st) (siteSubsetMatrix T X) := by
  ext p q
  obtain ⟨⟨r,f⟩,g⟩ := p
  obtain ⟨⟨s,f'⟩,g'⟩ := q
  let Y := siteSubsetMatrix (insert i T) X
  let e := siteSubsetNestedRetained (A:=A) S T st
  let G := fun a : A =>
    Y (r,siteInsertFun T i a (e.symm (f,g))) (s,siteInsertFun T i a (e.symm (f',g')))
  change (∑ a,G a)=siteSubsetMatrix T X (r,e.symm (f,g)) (s,e.symm (f',g'))
  have M := congrArg (fun N : Matrix (R×({j // j∈T}→A)) (R×({j // j∈T}→A)) ℂ =>
      N (r,e.symm (f,g)) (s,e.symm (f',g'))) (siteSubsetNested_trace T (insert i T) (Finset.subset_insert i T) X)
  let K := siteSubsetNestedRetained (A:=A) T (insert i T) (Finset.subset_insert i T)
  let F := fun h =>
    Y (r,K.symm (e.symm (f,g),h)) (s,K.symm (e.symm (f',g'),h))
  change (∑ a,F a)=_ at M
  have m (a : A) : G a = F (siteInsertSingletonEquiv T i it a) := by
    dsimp only [G,F,K]
    rw [siteInsert_single_merge T i it,siteInsert_single_merge T i it]
  simp_rw [m]
  exact (Equiv.sum_comp (siteInsertSingletonEquiv T i it) F).trans M

theorem siteInsert_tri_middle (S T : Finset I) (st : S⊆T) (i : I) (it : i∉T) (X : H) :
    ssaY (siteInsertTriMatrix S T st i it X)=siteSubsetMatrix S X := by
  unfold ssaY
  rw [siteInsert_tri_right]
  exact siteSubsetNested_trace S T st X

theorem siteInsert_tri_left (S T : Finset I) (st : S⊆T) (i : I) (it : i∉T) (X : H) :
    marginalL (siteInsertTriMatrix S T st i it X)=
      entropySquareReindex (siteInsertSplit S i (fun h=>it (st h))) (siteSubsetMatrix (insert i S) X) := by
  ext p q
  obtain ⟨a,r,f⟩ := p
  obtain ⟨a',s,f'⟩ := q
  let Y := siteSubsetMatrix (insert i T) X
  let e := siteSubsetNestedRetained (A:=A) S T st
  let F := fun g =>
    Y (r,siteInsertFun T i a (e.symm (f,g))) (s,siteInsertFun T i a' (e.symm (f',g)))
  change (∑ g,F g)=siteSubsetMatrix (insert i S) X (r,siteInsertFun S i a f) (s,siteInsertFun S i a' f')
  have M := congrArg (fun N : Matrix (R×({j // j∈insert i S}→A)) (R×({j // j∈insert i S}→A)) ℂ =>
      N (r,siteInsertFun S i a f) (s,siteInsertFun S i a' f'))
       (siteSubsetNested_trace (insert i S) (insert i T) (Finset.insert_subset_insert i st) X)
  let K := siteSubsetNestedRetained (A:=A) (insert i S) (insert i T) (Finset.insert_subset_insert i st)
  let G := fun g =>
    Y (r,K.symm (siteInsertFun S i a f,g)) (s,K.symm (siteInsertFun S i a' f',g))
  change (∑ g,G g)=_ at M
  let hh := Equiv.arrowCongr (siteInsertMidEquiv S T i it) (Equiv.refl A)
  have hm (g : {j : {k // k∈T} // j.1∉S}→A) : F g=G (hh g) := by
    dsimp only [F,G,K]
    rw [siteInsert_nested_merge S T st i it,siteInsert_nested_merge S T st i it]
    rfl
  simp_rw [hm]
  exact (Equiv.sum_comp hh G).trans M

#print axioms siteInsert_tri_right
#print axioms siteInsert_tri_left
end
end LeanSuite.PPTSlot
