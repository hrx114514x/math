import Suite.MatroidV22SparseMixedExact

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B V : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype V]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq V] [Nonempty C] [Nonempty V]

/-- The literal varying-exception condition in Theorem 6(2); reserve one
entire color even when no summand was originally marked exceptional. -/
theorem sparse_mixed_transversal_varying_exceptions
    (part : C→E→B) (r : C×B→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (exceptional : C→B→Prop) (adj : C→B→E→V→Prop)
    (hMatch : ∀ c b,¬exceptional c b → ∀ S, (∀ e∈S,part c e=b) →
      (r (c,b) S=S.card ↔ ∃ a : E→Option V, Set.InjOn a (↑S : Set E) ∧
        ∀ e∈S,∃ v,a e=some v ∧ adj c b e v))
    (x q : E→ℝ) (hx : ∀ e,0<x e)
    (hFeas : ∀ c A,rankLoad x A≤sparseDirectRank part r c A)
    (d : ℕ) (hd : 10^10≤d+1) (hK : Fintype.card C=d+1)
    (hCount : ∀ e,((Finset.univ : Finset C).filter (fun c => exceptional c (part c e))).card≤
      Fintype.card C/1000-1) :
    ∃ S : Finset E,(∀ c,sparseDirectRank part r c S=S.card) ∧
      (∑ e : E,q e*x e)≤(d:ℝ)*rankLoad q S := by
  classical
  let c₀ : C := Classical.choice inferInstance
  let ret (c : C) (b : B) := c=c₀ ∨ exceptional c b
  let m := Fintype.card C/1000
  have hmpos : 0<m := by dsimp [m]; rw [hK]; omega
  have hm : (m:ℝ)≤(Fintype.card C:ℝ)/1000 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<1000)).mpr
    exact_mod_cast (Nat.div_mul_le_self (Fintype.card C) 1000)
  have hcnt (e : E) : ((Finset.univ : Finset C).filter (fun c => ret c (part c e))).card≤m := by
    let A := (Finset.univ : Finset C).filter (fun c => exceptional c (part c e))
    have hEq : ((Finset.univ : Finset C).filter (fun c => ret c (part c e)))=insert c₀ A := by
      ext c
      simp [A,ret]
    rw [hEq]
    have h1 := Finset.card_insert_le c₀ A
    have h2 : A.card≤m-1 := hCount e
    omega
  exact sparse_mixed_transversal_exact_weighted part r hr ret c₀ (fun _ => Or.inl rfl) adj
    (fun c b h => hMatch c b (fun hh => h (Or.inr hh))) x q hx hFeas d hd hK m hm (by
      intro e
      convert hcnt e using 2
      ext c
      simp only [Finset.mem_filter])

/-- Theorem 6(1) on actual color rank functions with the supplied graph
presentations, before restoring discarded zero-mass coordinates. -/
theorem sparse_mixed_transversal_fixed_exceptions
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (A : Finset C) (adj : C→E→V→Prop)
    (hMatch : ∀ c,c∉A → ∀ S,
      (r c S=S.card ↔ ∃ a : E→Option V, Set.InjOn a (↑S : Set E) ∧
        ∀ e∈S,∃ v,a e=some v ∧ adj c e v))
    (x q : E→ℝ) (hx : ∀ e,0<x e)
    (hFeas : ∀ c S,rankLoad x S≤r c S)
    (d : ℕ) (hd : 10^10≤d+1) (hK : Fintype.card C=d+1)
    (hCount : A.card≤Fintype.card C/1000) :
    ∃ S : Finset E,(∀ c,r c S=S.card) ∧ (∑ e : E,q e*x e)≤(d:ℝ)*rankLoad q S := by
  classical
  let c₀ : C := if h : A.Nonempty then h.choose else Classical.choice inferInstance
  let ret (c : C) (_ : Unit) := c∈insert c₀ A
  let part (_ : C) (_ : E) : Unit := ()
  let R (p : C×Unit) := r p.1
  have hR : FiniteRankAxioms R := ⟨fun p => hr.zero p.1,fun p => hr.cardLe p.1,
    fun p => hr.singleton p.1,fun p _ _ h => hr.mono p.1 h,fun p => hr.submod p.1⟩
  have hEq (c : C) (S : Finset E) : sparseDirectRank part R c S=r c S := by
    simp [sparseDirectRank,part,R]
  let m := Fintype.card C/1000
  have hmpos : 0<m := by dsimp [m]; rw [hK]; omega
  have hm : (m:ℝ)≤(Fintype.card C:ℝ)/1000 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<1000)).mpr
    exact_mod_cast (Nat.div_mul_le_self (Fintype.card C) 1000)
  have hcnt (e : E) : ((Finset.univ : Finset C).filter (fun c => ret c (part c e))).card≤m := by
    have hEq' : ((Finset.univ : Finset C).filter (fun c => ret c (part c e)))=insert c₀ A := by
      ext c
      simp [ret]
    rw [hEq']
    by_cases h : A.Nonempty
    · have hc : c₀∈A := by simpa only [c₀,dif_pos h] using h.choose_spec
      rwa [Finset.insert_eq_of_mem hc]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      change ({c₀} : Finset C).card≤m
      rw [Finset.card_singleton]
      exact hmpos
  obtain ⟨S,hS,hV⟩ := sparse_mixed_transversal_exact_weighted part R hR ret c₀
    (fun _ => Finset.mem_insert_self _ _) (fun c _ => adj c)
    (fun c b hb T _ => hMatch c (fun hc => hb (Finset.mem_insert_of_mem hc)) T)
    x q hx (fun c T => (hEq c T).symm ▸ hFeas c T) d hd hK m hm (by
      intro e
      convert hcnt e using 2
      ext c
      simp only [Finset.mem_filter])
  exact ⟨S,fun c => (hEq c S).symm.trans (hS c),hV⟩

#print axioms sparse_mixed_transversal_varying_exceptions
#print axioms sparse_mixed_transversal_fixed_exceptions
end
end MatroidBounds
