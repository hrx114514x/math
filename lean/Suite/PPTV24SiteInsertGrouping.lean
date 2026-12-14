import Suite.PPTV24SiteSubsetNesting
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL marginalR)
noncomputable section
variable {I A R : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
 [Fintype R] [DecidableEq R]
local notation "H" => Matrix (R×(I→A)) (R×(I→A)) ℂ

def siteInsertFun (T : Finset I) (i : I) (a : A) (x : {j // j∈T}→A) :
    {j // j∈insert i T}→A :=
  fun j => if h : j.1=i then a else x ⟨j.1,(Finset.mem_insert.mp j.2).resolve_left h⟩

def siteInsertSplit (T : Finset I) (i : I) (it : i∉T) :
    (R×({j // j∈insert i T}→A)) ≃ (A×(R×({j // j∈T}→A))) where
  toFun p := (p.2 ⟨i,Finset.mem_insert_self i T⟩,p.1,fun j=>p.2 ⟨j.1,Finset.mem_insert_of_mem j.2⟩)
  invFun p := (p.2.1,siteInsertFun T i p.1 p.2.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext j
      by_cases h : j.1=i
      · have e : j=(⟨i,Finset.mem_insert_self i T⟩:{j // j∈insert i T}) := Subtype.ext h
        subst j
        simp [siteInsertFun]
      · simp [siteInsertFun,h]
  right_inv p := by
    apply Prod.ext
    · simp [siteInsertFun]
    · apply Prod.ext
      · rfl
      · funext j
        have h : j.1≠i := by
          intro eq
          apply it
          simpa [←eq] using j.2
        simp [siteInsertFun,h]

def siteInsertMidEquiv (S T : Finset I) (i : I) (it : i∉T) :
    {j : {k // k∈T} // j.1∉S} ≃ {j : {k // k∈insert i T} // j.1∉insert i S} where
  toFun j := ⟨⟨j.1.1,Finset.mem_insert_of_mem j.1.2⟩,by
    have h : j.1.1≠i := fun he=>it (he ▸ j.1.2)
    simpa [Finset.mem_insert,h] using j.2⟩
  invFun j := ⟨⟨j.1.1,(Finset.mem_insert.mp j.1.2).resolve_left (fun e=>j.2 (Finset.mem_insert.mpr (Or.inl e)))⟩,
    fun h=>j.2 (Finset.mem_insert_of_mem h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem siteInsert_nested_merge (S T : Finset I) (st : S⊆T) (i : I) (it : i∉T)
    (a : A) (f : {j // j∈S}→A) (g : {j : {k // k∈T} // j.1∉S}→A) :
    siteInsertFun T i a ((siteSubsetNestedRetained S T st).symm (f,g)) =
      (siteSubsetNestedRetained (insert i S) (insert i T)
        (Finset.insert_subset_insert i st)).symm
        (siteInsertFun S i a f, fun j=>g ((siteInsertMidEquiv S T i it).symm j)) := by
  ext j
  have hi : i∉S := fun h=>it (st h)
  by_cases eq : (j:I)=i
  · simp [siteInsertFun,siteSubsetNestedRetained,siteSubsetInsideEquiv,Equiv.arrowCongr,eq,
      Finset.mem_insert]
  · by_cases z : (j:I)∈S <;>
      simp [siteInsertFun,siteSubsetNestedRetained,siteSubsetInsideEquiv,siteInsertMidEquiv,
        Equiv.arrowCongr,eq,z,Finset.mem_insert]

def siteInsertSingletonEquiv (T : Finset I) (i : I) (it : i∉T) :
    A≃({j : {k // k∈insert i T} // j.1∉T}→A) where
  toFun a := fun _=>a
  invFun f := f ⟨⟨i,Finset.mem_insert_self i T⟩,it⟩
  left_inv _ := rfl
  right_inv f := by
    funext j
    have eq : j.1.1=i := (Finset.mem_insert.mp j.1.2).resolve_right j.2
    exact congrArg f (Subtype.ext (Subtype.ext eq.symm))

theorem siteInsert_single_merge (T : Finset I) (i : I) (it : i∉T)
    (a : A) (f : {j // j∈T}→A) :
    siteInsertFun T i a f =
      (siteSubsetNestedRetained T (insert i T) (Finset.subset_insert i T)).symm
      (f,siteInsertSingletonEquiv T i it a) := by
  ext j
  by_cases eq : (j:I)=i
  · simp [siteInsertFun,siteSubsetNestedRetained,siteSubsetInsideEquiv,siteInsertSingletonEquiv,
      Equiv.arrowCongr,eq,it]
  · have ht := (Finset.mem_insert.mp j.2).resolve_left eq
    simp [siteInsertFun,siteSubsetNestedRetained,siteSubsetInsideEquiv,Equiv.arrowCongr,eq,ht]

#print axioms siteInsert_nested_merge
#print axioms siteInsert_single_merge
end
end LeanSuite.PPTSlot
