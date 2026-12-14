import Suite.FKSRetainBudgetComplete

/- The independently stated weighted theorem type in Formal Conjectures
   PR #10103 (statement commit 6c49a50), expressed on pinned Lean 4.19.
   No import of the PR's placeholder; the proof is from the actual
   nonuniform exact-marginal theorem.
   https://github.com/google-deepmind/formal-conjectures/pull/10103/files -/
namespace Arxiv.«2011.07097»
open scoped BigOperators
open FKS

universe u

/-- Finite simple hypergraphs on any decidable vertex type, including
types in a nonzero universe and types that need not be finite. -/
theorem fks_conjecture {V : Type u} [DecidableEq V] (E : Finset (Finset V))
    (hE : ∀ e∈E,e.Nonempty) (x w : Finset V→ℝ)
    (hx : ∀ e∈E,0≤x e) (_hw : ∀ e∈E,0≤w e)
    (hxv : ∀ v : V,∑ e∈E with v∈e,x e≤1) :
    ∃ M⊆E,(M : Set (Finset V)).PairwiseDisjoint id ∧
      ∑ e∈E,w e*x e≤∑ e∈M,((e.card:ℝ)-1+1/e.card)*w e := by
  classical
  let U := E.biUnion id
  let Eidx := Fin (Fintype.card (↥E))
  let Vidx := Fin (Fintype.card (↥U))
  let ei : Eidx≃↥E := (Fintype.equivFin ↥E).symm
  let vi : Vidx≃↥U := (Fintype.equivFin ↥U).symm
  let el (i : Eidx) := (ei i).val
  let vl (j : Vidx) := (vi j).val
  let ed (i : Eidx) : Finset Vidx := Finset.univ.filter (fun j=>vl j∈el i)
  have el_inj : Function.Injective el := fun _ _ h=>ei.injective (Subtype.ext h)
  have vl_inj : Function.Injective vl := fun _ _ h=>vi.injective (Subtype.ext h)
  have ed_mem (i : Eidx) (j : Vidx) : j∈ed i↔vl j∈el i := by simp [ed]
  have extract (i : Eidx) (v : V) (h : v∈el i) : ∃ j∈ed i,vl j=v := by
    have X : v∈U := Finset.mem_biUnion.mpr ⟨el i,(ei i).prop,h⟩
    let j := vi.symm ⟨v,X⟩
    have J : vl j=v := congrArg Subtype.val (vi.apply_symm_apply ⟨v,X⟩)
    exact ⟨j,(ed_mem i j).mpr (J.symm ▸ h),J⟩
  have ed_image (i : Eidx) : (ed i).image vl=el i := by
    ext v
    refine ⟨?_,fun h=>Finset.mem_image.mpr (extract i v h)⟩
    intro H
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp H
    exact (ed_mem i j).mp hj
  have size (i : Eidx) : (ed i).card=(el i).card :=
    (Finset.card_image_of_injective _ vl_inj).symm.trans (congrArg Finset.card (ed_image i))
  have ed_nonempty (i : Eidx) : (ed i).Nonempty := by
    obtain ⟨v,hv⟩:=hE (el i) (ei i).prop
    obtain ⟨j,hj,_⟩:=extract i v hv
    exact ⟨j,hj⟩
  have allIndex : (Finset.univ : Finset Eidx).image el=E := by
    ext e
    constructor
    · intro M
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp M
      exact (ei i).prop
    · intro M
      exact Finset.mem_image.mpr ⟨ei.symm ⟨e,M⟩,Finset.mem_univ _,
        congrArg Subtype.val (ei.apply_symm_apply ⟨e,M⟩)⟩
  have indexSum (a : Finset V→ℝ) : (∑ i:Eidx,a (el i))=∑ e∈E,a e := by
    calc
      _ = ∑ e∈(Finset.univ : Finset Eidx).image el,a e :=
        (Finset.sum_image (fun i _ j _ q=>el_inj q)).symm
      _ = _ := congrArg (fun S : Finset (Finset V)=>∑ e∈S,a e) allIndex
  have feas : Feasible ed (fun i=>x (el i)) := by
    refine ⟨fun i=>hx (el i) (ei i).prop,?_⟩
    intro j
    change (∑ i∈(Finset.univ : Finset Eidx).filter (fun i=>j∈ed i),x (el i))≤1
    rw [Finset.sum_filter]
    simp_rw [ed_mem]
    have H := indexSum (fun e=>if vl j∈e then x e else 0)
    have HX := hxv (vl j)
    rw [Finset.sum_filter] at HX
    exact H.le.trans HX
  obtain ⟨p,hp,hm⟩:=general_nonuniform_FKS ed ed_nonempty _ feas
  obtain ⟨m,mat,W⟩:=weighted_of_law ed ed_nonempty (fun i=>x (el i)) (fun i=>w (el i)) p hp hm
  refine ⟨m.image el,?_,?_,?_⟩
  · intro e H
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp H
    exact (ei i).prop
  · intro e he f hf ne
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp he
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hf
    apply Finset.disjoint_left.mpr
    intro v ve vf
    obtain ⟨l,hl,lv⟩:=extract i v ve
    exact Finset.disjoint_left.mp (mat i hi j hj (fun H=>ne (congrArg el H))) hl
      ((ed_mem j l).mpr (lv.symm ▸ vf))
  · simp only [rankFactor,size] at W
    rw [indexSum (fun e=>w e*x e)] at W
    rw [Finset.sum_image (fun i _ j _ q=>el_inj q)]
    exact W

#print axioms fks_conjecture
end Arxiv.«2011.07097»
