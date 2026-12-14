import Suite.MatroidV22SparseProductSupport
import Suite.MatroidV10ClientClassification
import Suite.MatroidV22SparseMixedMarginal
import Suite.MatroidV22SparseMixedDirectRank

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E B C V : Type} [Fintype E] [Fintype B] [Fintype C] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq C] [DecidableEq V] [Nonempty V]

/-- Joint law of genuine copies, with tagged right slots and ordinary
capacity bounds depending on the element's own original summand. -/
theorem sparse_mixed_transversal_product_support
    (part : C → E → B) (r : C × B → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (retained : C → B → Prop) (adj : C → B → E → V → Prop)
    (hMatch : ∀ c b, ¬retained c b → ∀ S, (∀ e∈S,part c e=b) →
      r (c,b) S=S.card → ∃ a : E → Option V, Set.InjOn a (↑S : Set E) ∧
        ∀ e∈S, ∃ v,a e=some v ∧ adj c b e v)
    (x : E → ℝ) (hx : ∀ e,0<x e) (hFeas : ∀ c A,rankLoad x A≤sparseDirectRank part r c A) :
    ∃ w : E × (C → B × V) → ℝ, (∀ a,0≤w a) ∧
      (∀ e,(∑ a : C → B × V,w (e,a))=x e) ∧
      (∀ a,0<w a → ∀ c,(a.2 c).1=part c a.1 ∧
        (¬retained c (part c a.1) → adj c (part c a.1) a.1 (a.2 c).2)) ∧
      (∀ c b v, ¬retained c b →
        (∑ a : E × (C → B × V),if a.2 c=(b,v) then w a else 0)≤1) ∧
      (∀ e (a a' : C→B×V) (c : C),0<w (e,a) → 0<w (e,a') →
        0<w (e,Function.update a c (a' c))) := by
  classical
  let dummy : V := Classical.choice inferInstance
  have hM (c : C) (b : B) : ∃ m : E → V → ℝ, (∀ e v,0≤m e v) ∧
      (∀ e,(∑ v : V,m e v)=if part c e=b then x e else 0) ∧
      (¬retained c b → (∀ e v,0<m e v → part c e=b ∧ adj c b e v) ∧
        ∀ v,(∑ e : E,m e v)≤1) := by
    by_cases h : retained c b
    · refine ⟨fun e v => if part c e=b ∧ v=dummy then x e else 0,?_,?_,fun hh => (hh h).elim⟩
      · intro e v
        dsimp only
        split <;> (first | exact (hx _).le | exact le_rfl)
      · intro e
        by_cases he : part c e=b <;> simp [he,Finset.sum_ite_eq']
    · let D := (Finset.univ : Finset E).filter (fun e => part c e=b)
      let rr : Unit → Finset E → ℕ := fun _ => r (c,b)
      have hAxioms : FiniteRankAxioms rr :=
        ⟨fun _ => hr.zero _,fun _ => hr.cardLe _,fun _ => hr.singleton _,
          fun _ _ _ h => hr.mono (c,b) h,fun _ => hr.submod (c,b)⟩
      have hOn (S : Finset E) (hS : S⊆D) (e : E) (he : e∈S) : part c e=b :=
        (Finset.mem_filter.mp (hS he)).2
      have hR (S : Finset E) (hS : S⊆D) : sparseDirectRank part r c S = rr () S :=
        direct_sum_same_part_rank (part c) (fun b' => r (c,b')) _ (fun _ => rfl)
          (fun _ => hr.zero _) S b (hOn S hS)
      obtain ⟨m,hm,hAdj,hRows,hCols⟩ := sparse_transversal_fractional_representatives_on_domain
        D rr hAxioms (adj c b) (fun S hS => hMatch c b h S (hOn S hS))
        x (fun e => (hx e).le) (fun S hS => by rw [← hR S hS]; exact hFeas c S)
      exact ⟨m,hm,fun e => by simpa [D] using hRows e,
        fun _ => ⟨fun e v he => ⟨(Finset.mem_filter.mp (hAdj e v he).1).2,(hAdj e v he).2⟩,hCols⟩⟩
  choose m hm using hM
  let mass (e : E) (c : C) (p : B × V) := m c p.1 e p.2
  have hRows (e : E) (c : C) : (∑ p : B × V,mass e c p)=x e := by
    rw [Fintype.sum_prod_type]
    simp only [mass,(hm _ _).2.1,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  obtain ⟨w,hw,hW,hMarg,hSup⟩ := sparse_construct_fractional_copies_iff_support x hx mass
    (fun e c p => (hm c p.1).1 e p.2) hRows
  refine ⟨w,hw,hW,?_,?_,?_⟩
  · intro a ha c
    have hh := (hSup a).mp ha c
    have hTag : (a.2 c).1=part c a.1 := by
      apply Classical.byContradiction
      intro hn
      have hTot := (hm c (a.2 c).1).2.1 a.1
      rw [if_neg (Ne.symm hn)] at hTot
      have hSel := Finset.single_le_sum (f := m c (a.2 c).1 a.1)
        (fun v _ => (hm c (a.2 c).1).1 a.1 v) (Finset.mem_univ (a.2 c).2)
      exact (not_lt_of_ge (hSel.trans hTot.le)) hh
    refine ⟨hTag,fun hn => ?_⟩
    have hg := ((hm c (a.2 c).1).2.2 (by simpa [hTag] using hn)).1 _ _ hh
    simpa [hTag] using hg.2
  · intro c b v hb
    rw [Fintype.sum_prod_type]
    simp_rw [hMarg]
    exact ((hm c b).2.2 hb).2 v

  · intro e a a' c ha ha'
    apply (hSup _).mpr
    intro i
    by_cases hi : i=c
    · subst i
      simpa only [Function.update_self] using (hSup _).mp ha' c
    · simpa only [Function.update_of_ne hi] using (hSup _).mp ha i

#print axioms sparse_mixed_transversal_product_support
end
end MatroidBounds
