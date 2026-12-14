import Suite.MatroidV10SparseDirectSumClip

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E C : Type} [Fintype E] [DecidableEq E] [Fintype C]

/-- Direct-sum closure is exactly the union of its local closures.
    No matroid refinement or additional closure identities are assumed. -/
theorem sparse_direct_sum_closure_member
    (r : C → Finset E → ℕ) (n : C → ℕ) (part : ∀ c,E → Fin (n c))
    (loc : ∀ c,Fin (n c) → Finset E → ℕ)
    (hSplit : ∀ c F,r c F=∑ b,loc c b (F.filter (fun e => part c e=b)))
    (P : Finset E) (c : C) (e : E) :
    e∈actualRankClosure (r c) P ↔
      e∈actualRankClosure (loc c (part c e)) (P.filter (fun a => part c a=part c e)) := by
  classical
  have hInsert : r c (insert e P) =
      (∑ b ∈ Finset.univ.erase (part c e),loc c b (P.filter (fun a => part c a=b)))+
        loc c (part c e) (insert e (P.filter (fun a => part c a=part c e))) := by
    rw [hSplit,← Finset.sum_erase_add _ _ (Finset.mem_univ (part c e))]
    congr 1
    · apply Finset.sum_congr rfl
      intro b hb
      rw [filter_part_insert,if_neg (Ne.symm (Finset.mem_erase.mp hb).1)]
    · rw [filter_part_insert,if_pos rfl]
  have hBase : r c P =
      (∑ b ∈ Finset.univ.erase (part c e),loc c b (P.filter (fun a => part c a=b)))+
        loc c (part c e) (P.filter (fun a => part c a=part c e)) := by
    rw [hSplit,← Finset.sum_erase_add _ _ (Finset.mem_univ (part c e))]
  simp only [actualRankClosure,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [hInsert,hBase,Nat.add_left_cancel_iff]

/-- Exact slack ledger of original closures and their split summands.
    This identifies the bound in SparseDirectSumClip with s(P)−s₀(P). -/
theorem sparse_direct_sum_closure_slack
    (r : C → Finset E → ℕ) (n : C → ℕ) (part : ∀ c,E → Fin (n c))
    (loc : ∀ c,Fin (n c) → Finset E → ℕ)
    (hSplit : ∀ c F,r c F=∑ b,loc c b (F.filter (fun e => part c e=b)))
    (P : Finset E) (hInd : commonRankIndependent r P) (x : E → ℝ) :
    let D := Σ c : C, Fin (n c)
    let dom (i : D) := Finset.univ.filter (fun e => part i.1 e=i.2)
    let pick (i : D) := P.filter (fun e => part i.1 e=i.2)
    let close (i : D) := actualRankClosure (loc i.1 i.2) (pick i)∩dom i
    let slack (i : D) := (loc i.1 i.2 (pick i):ℝ)-rankLoad x (close i)
    (∑ i ∈ (Finset.univ : Finset D).filter (fun i => 1<loc i.1 i.2 (dom i)),slack i) =
      (∑ c : C, ((P.card:ℝ)-rankLoad x (actualRankClosure (r c) P))) -
      ∑ i ∈ (Finset.univ : Finset D).filter (fun i => loc i.1 i.2 (dom i)≤1),slack i := by
  classical
  dsimp only
  let D := Σ c : C, Fin (n c)
  let dom (i : D) := Finset.univ.filter (fun e => part i.1 e=i.2)
  let pick (i : D) := P.filter (fun e => part i.1 e=i.2)
  let close (i : D) := actualRankClosure (loc i.1 i.2) (pick i)∩dom i
  let slack (i : D) := (loc i.1 i.2 (pick i):ℝ)-rankLoad x (close i)
  have hClose (c : C) (b : Fin (n c)) :
      close ⟨c,b⟩=(actualRankClosure (r c) P).filter (fun e => part c e=b) := by
    ext e
    simp only [close,dom,pick,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h,hb⟩
      refine ⟨(sparse_direct_sum_closure_member r n part loc hSplit P c e).mpr ?_,hb⟩
      rwa [hb]
    · rintro ⟨h,hb⟩
      refine ⟨?_,hb⟩
      have hh := (sparse_direct_sum_closure_member r n part loc hSplit P c e).mp h
      rwa [hb] at hh
  have hTotal : (∑ i : D,slack i) =
      ∑ c : C,((P.card:ℝ)-rankLoad x (actualRankClosure (r c) P)) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    simp only [slack,Finset.sum_sub_distrib]
    have hR : (∑ b : Fin (n c),(loc c b (P.filter (fun e => part c e=b)):ℝ))=P.card := by
      have h := (hSplit c P).symm.trans (hInd c)
      exact_mod_cast h
    simp only [pick] at *
    rw [hR]
    congr 1
    simp_rw [hClose]
    exact Finset.sum_fiberwise _ (part c) x
  have hh := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset D))
    (p := fun i => 1<loc i.1 i.2 (dom i)) (f := slack)
  simp only [not_lt] at hh
  exact eq_sub_of_add_eq (hh.trans hTotal)

#print axioms sparse_direct_sum_closure_member
#print axioms sparse_direct_sum_closure_slack
end
end MatroidBounds
