import Suite.MatroidV22SparseMixedDirectRank
import Suite.MatroidV22SparseContractDirectSum
import Suite.MatroidV10SparseInsertionDomains
import Suite.MatroidV10SparseInsertionIncidence

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B]

/-- Clip only exceptional summands after the prescribed labels'
ordinary contacts have already been set to zero. -/
theorem sparse_ordinary_deleted_exceptional_clip
    (part : C→E→B) (loc : C×B→Finset E→ℕ) (R : C→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p S,loc p S≤S.card)
    (ordinary : C×B→Prop) (L : Finset E)
    (w : E→ℝ) (hw : ∀ e,0≤w e) (hFeas : ∀ c S,rankLoad w S≤R c S)
    (hZero : ∀ c b,ordinary (c,b) → (∃ a∈L,part c a=b) → ∀ e,part c e=b → w e=0)
    (h : ℝ) (h0' : 0≤h) (hTwo : L.card≤2)
    (hInc : ∀ a∈L,((Finset.univ.filter (fun p : C×B => part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤h) :
    ∃ y : E→ℝ, (∀ e,0≤y e ∧ y e≤w e) ∧
      (∀ c S,rankLoad y S≤finiteContractRank (R c) L S) ∧
      (∑ e : E,(w e-y e))≤2*h := by
  classical
  let dom (p : C×B) := Finset.univ.filter (fun e => part p.1 e=p.2 ∧ ¬ordinary p)
  let T := (Finset.univ : Finset (C×B)).filter (fun p => ¬ordinary p)
  have hLoc (c : C) (b : B) (S : Finset E) (hS : ∀ e∈S,part c e=b) :
      R c S=loc (c,b) S := direct_sum_same_part_rank (part c) (fun b => loc (c,b))
      (R c) (hR c) (fun b => h0 (c,b)) S b hS
  have hWFeas (p : C×B) (S : Finset E) (hS : S⊆dom p) :
      rankLoad w S≤finiteContractRank (loc p) ∅ S := by
    have hh : rankLoad w S≤loc p S := by
      have he := hLoc p.1 p.2 S (fun e he => (Finset.mem_filter.mp (hS he)).2.1)
      exact he ▸ hFeas _ S
    simpa [finiteContractRank,h0] using hh
  obtain ⟨y,hy,hNew,hCost⟩ := sparse_insertion_actual_domains T loc (fun _ => ∅)
    (fun p => L∩dom p) dom hm hs hc w hw hWFeas
  have hDegree (a : E) (ha : a∈L) : ((T.filter (fun p => a∈dom p)).card:ℝ)≤h := by
    have he : T.filter (fun p => a∈dom p)=
        Finset.univ.filter (fun p : C×B => part p.1 a=p.2 ∧ ¬ordinary p) := by
      ext p
      simp only [T,dom,Finset.mem_filter,Finset.mem_univ,true_and]
      tauto
    rw [he]
    exact hInc a ha
  have hCost' := hCost.trans (sparse_insertion_exception_count T L dom h h0' hTwo hDegree)
  refine ⟨y,hy,?_,?_⟩
  · intro c S
    rw [sparse_contract_direct_sum_exact part loc R hR hm L c S,
      ← sparse_direct_volume_partition (part c) y S,Nat.cast_sum]
    apply Finset.sum_le_sum
    intro b _
    let U := S.filter (fun e => part c e=b)
    let J := L.filter (fun e => part c e=b)
    change rankLoad y U≤finiteContractRank (loc (c,b)) J U
    by_cases ho : ordinary (c,b)
    · by_cases ha : ∃ a∈L,part c a=b
      · have hZ : rankLoad y U=0 := Finset.sum_eq_zero (fun e he =>
          le_antisymm ((hy e).2.trans_eq (hZero c b ho ha e (Finset.mem_filter.mp he).2)) (hy e).1)
        rw [hZ]
        positivity
      · have hJ : J=∅ := by
          ext e
          simp only [J,Finset.mem_filter,Finset.not_mem_empty,iff_false]
          exact fun h => ha ⟨e,h.1,h.2⟩
        have he := hLoc c b U (fun e he => (Finset.mem_filter.mp he).2)
        have hDown : rankLoad y U≤rankLoad w U := Finset.sum_le_sum (fun e _ => (hy e).2)
        rw [hJ]
        simpa [finiteContractRank,h0,← he] using hDown.trans (hFeas c U)
    · have hU : U⊆dom (c,b) := fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp he).2,ho⟩
      have hJ : L∩dom (c,b)=J := by
        ext e
        simp [dom,J,ho]
      have hh := hNew (c,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩) U hU
      rw [Finset.empty_union,hJ] at hh
      exact hh
  · rw [Finset.sum_sub_distrib]
    exact hCost'

#print axioms sparse_ordinary_deleted_exceptional_clip
end
end MatroidBounds
