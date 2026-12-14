import Suite.PPTProductZerosSymmetricOrbitSpan
import Mathlib.Data.Sym.Card
import Mathlib.Data.Multiset.Sort

namespace LeanSuite.PPTSlot
open Finset

def pencilTupleSym {j : ℕ} (u : Fin j→Fin 3) : Sym (Fin 3) j :=
  ⟨(univ : Finset (Fin j)).val.map u,by simp⟩

theorem pencil_tuple_multiset_count {j : ℕ} (u : Fin j→Fin 3) (a : Fin 3) :
    (pencilTupleSym u).val.count a=pencilInputPowersCounts u a := by
  change ((univ : Finset (Fin j)).val.map u).count a=_
  rw [Multiset.count_map,←Finset.filter_val]
  change (univ.filter (fun i=>a=u i)).card=(univ.filter (fun i=>u i=a)).card
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,eq_comm]

private theorem pencil_fin_range_univ_val (j : ℕ) :
    (univ : Finset (Fin j)).val = (List.finRange j : Multiset (Fin j)) := by
  have Q : (List.finRange j).toFinset=(univ : Finset (Fin j)) := by
    ext i
    simp
  have V := congrArg Finset.val Q
  change (Multiset.dedup (List.finRange j : Multiset (Fin j)))=univ.val at V
  rw [Multiset.dedup_eq_self.mpr (by exact List.nodup_finRange j)] at V
  exact V.symm

private theorem pencil_list_tuple (l : List (Fin 3)) (n : ℕ) (hn : l.length=n) :
    ∃ u : Fin n→Fin 3,(pencilTupleSym u).val=(l : Multiset (Fin 3)) := by
  cases hn
  refine ⟨l.get,?_⟩
  change (univ : Finset (Fin l.length)).val.map l.get=(l : Multiset (Fin 3))
  rw [pencil_fin_range_univ_val]
  calc
    _ = ((List.map l.get (List.finRange l.length) : List (Fin 3)) : Multiset (Fin 3)) := rfl
    _ = ((List.ofFn l.get) : Multiset (Fin 3)) :=
      congrArg (fun ys : List (Fin 3)=>(ys : Multiset (Fin 3))) (List.ofFn_eq_map (f:=l.get)).symm
    _ = (l : Multiset (Fin 3)) := by rw [List.ofFn_get]

theorem pencil_tuple_sym_surjective (j : ℕ) :
    Function.Surjective (pencilTupleSym (j:=j)) := by
  classical
  intro s
  let l := s.val.sort (·≤·)
  have E : (l : Multiset (Fin 3))=s.val := Multiset.sort_eq (·≤·) _
  have L : l.length=j := by exact (congrArg Multiset.card E).trans s.property
  obtain ⟨u,H⟩ := pencil_list_tuple l j L
  exact ⟨u,Subtype.ext (H.trans E)⟩

noncomputable def pencilHistToSym {j : ℕ} (a : PencilInputPowerHist j) : Sym (Fin 3) j :=
  pencilTupleSym a.property.choose

theorem pencil_hist_to_sym_count {j : ℕ} (a : PencilInputPowerHist j) (c : Fin 3) :
    (pencilHistToSym a).val.count c=a.val c := by
  unfold pencilHistToSym
  rw [pencil_tuple_multiset_count,a.property.choose_spec]

theorem pencil_hist_to_sym_bijective (j : ℕ) :
    Function.Bijective (pencilHistToSym (j:=j)) := by
  constructor
  · intro a b E
    apply Subtype.ext
    funext c
    rw [←pencil_hist_to_sym_count a c,←pencil_hist_to_sym_count b c,E]
  · intro s
    obtain ⟨u,E⟩ := pencil_tuple_sym_surjective j s
    let a : PencilInputPowerHist j := ⟨pencilInputPowersCounts u,⟨u,rfl⟩⟩
    refine ⟨a,?_⟩
    rw [←E]
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro c
    rw [pencil_hist_to_sym_count,pencil_tuple_multiset_count]

theorem pencil_input_symmetric_dimension (j : ℕ) :
    Fintype.card (PencilInputPowerHist j) = (j+2).choose 2 := by
  classical
  rw [Fintype.card_congr (Equiv.ofBijective _ (pencil_hist_to_sym_bijective j)),
    Sym.card_sym_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq]
  rw [show 3+j-1=j+2 by omega]
  have C := Nat.choose_symm (n:=j+2) (k:=2) (by omega)
  rw [show j+2-2=j by omega] at C
  exact C

end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_input_symmetric_dimension
