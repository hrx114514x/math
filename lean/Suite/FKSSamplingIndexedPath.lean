import Suite.FKSSamplingSixPathGeometry
import Mathlib.Data.List.FinRange

namespace FKS
open SimpleGraph

/-- Turn a consecutive enumeration into the actual ordered graph walk. -/
theorem indexed_chain_walk {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (v : Fin (n+1)→V) (h : ∀ i : Fin n,G.Adj (v i.castSucc) (v i.succ)) :
    ∃ p : G.Walk (v 0) (v (Fin.last n)),
      p.support=List.ofFn v ∧ ∀ i : Fin n, s(v i.castSucc,v i.succ)∈p.edges := by
  induction n with
  | zero =>
    refine ⟨Walk.nil, ?_, ?_⟩
    · simp only [Walk.support_nil,List.ofFn_succ,List.ofFn_zero]
    · exact fun i=> Fin.elim0 i
  | succ n ih =>
    let w := fun i : Fin (n+1) => v i.succ
    have Ha (i : Fin n) : i.castSucc.succ=i.succ.castSucc := Fin.ext rfl
    obtain ⟨p,hp,he⟩ := ih w (fun i => by
      change G.Adj (v i.castSucc.succ) (v i.succ.succ)
      rw [Ha i]; exact h i.succ)
    let a : G.Adj (v 0) (w 0) := h 0
    let r : G.Walk (v 0) (v (Fin.last (n+1))) := Walk.cons a p
    refine ⟨r,?_,?_⟩
    · simpa only [r,Walk.support_cons,List.ofFn_succ,w] using
        congrArg (fun x => v 0 :: x) hp
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact List.mem_cons_self
      · rw [show j.succ.castSucc=j.castSucc.succ from (Ha j).symm] at *
        exact List.mem_cons_of_mem _ (he j)

/-- The connected shape from the original six labels is an actual
simple ground walk, with both end edges represented literally. -/
theorem six_labels_admit_simple_ground_walk {V E : Type} [DecidableEq V]
    (ed : E→Finset V) (e : Fin 6→E)
    (hRank : ∀ i,(ed (e i)).card=2)
    (hNear : ∀ i : Fin 5, ¬Disjoint (ed (e i.castSucc)) (ed (e i.succ)))
    (hFar : ∀ i j : Fin 6,i.val+1 < j.val → Disjoint (ed (e i)) (ed (e j))) :
    ∃ v : Fin 7→V, ∃ p : (groundTwoGraph ed).Walk (v 0) (v 6),
      p.IsPath ∧ ∀ i : Fin 6, ed (e i)={v i.castSucc,v i.succ} ∧
        s(v i.castSucc,v i.succ)∈p.edges := by
  obtain ⟨v,hv,hE⟩ := six_link_edges_are_ground_path (ed∘e) hRank hNear hFar
  have hA (i : Fin 6) : (groundTwoGraph ed).Adj (v i.castSucc) (v i.succ) :=
    ⟨fun h => (show i.castSucc≠i.succ by intro h; have H:=congrArg Fin.val h; dsimp at H; omega)
      (hv h),e i,hE i⟩
  obtain ⟨p,hp,he⟩ := indexed_chain_walk (groundTwoGraph ed) 6 v hA
  refine ⟨v,p,(Walk.isPath_def p).mpr ?_,fun i=>⟨hE i,he i⟩⟩
  rw [hp]
  exact List.nodup_ofFn.mpr hv

#print axioms six_labels_admit_simple_ground_walk
end FKS
