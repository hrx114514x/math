import Suite.MatroidColoredTraceDensity
import Suite.MatroidTightExceptionBudget
import Suite.MatroidSaturatedDecomposition

namespace MatroidBounds
open scoped BigOperators
set_option maxHeartbeats 0
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E]

/-- General.tex §2's actual density/exceptional-support theorem. The top
    sets, finite saturated gap blocks, and exceptional support are
    constructed from rank axioms and a strictly positive extreme point. -/
theorem exact_density_and_exceptional_support (x : E → ℝ) (rank : C → Finset E → ℕ)
    (hx : RankFeasible (fun p : C × Finset E => p.2)
      (fun p => (rank p.1 p.2 : ℝ)) x)
    (hpos : ∀ e, 0 < x e)
    (hext : ∀ y z, RankFeasible (fun p : C × Finset E => p.2)
      (fun p => (rank p.1 p.2 : ℝ)) y →
      RankFeasible (fun p : C × Finset E => p.2)
      (fun p => (rank p.1 p.2 : ℝ)) z →
      (∀ e, x e = (y e+z e)/2) → y = x ∧ z = x)
    (hzero : ∀ c, rank c ∅ = 0)
    (hmono : ∀ c ⦃A B⦄, A ⊆ B → rank c A ≤ rank c B)
    (hsubmod : ∀ c A B, rank c (A ∪ B) + rank c (A ∩ B) ≤ rank c A + rank c B) :
    ∃ (top : C → Finset E) (n : C → ℕ)
      (G : ∀ c, Fin (n c) → SaturatedGap x (rank c)) (I : Finset E),
      (∀ c, Tight x (rank c) (top c) ∧ ∀ A, Tight x (rank c) A → A ⊆ top c) ∧
      (∀ c e, e ∈ top c → ∃ d, e ∈ (G c d).block) ∧
      (∀ e, e ∈ I ↔ (∃ c, e ∉ top c) ∨
        (∃ c d, 2 ≤ rank c (G c d).hi - rank c (G c d).lo ∧ e ∈ (G c d).block)) ∧
      Fintype.card E ≤ (∑ c : C, n c) ∧
      0 ≤ (Fintype.card C : ℝ)*rankLoad x Finset.univ-Fintype.card E ∧
      rankLoad x I ≤ 2*((Fintype.card C : ℝ)*rankLoad x Finset.univ-Fintype.card E) := by
  classical
  have ht (c : C) := top_tight_exists x (rank c) (hzero c)
    (fun A => hx.2 (c,A)) (hsubmod c)
  choose top ht using ht
  have hg (c : C) := construct_saturated_decomposition x (rank c) ∅ (top c)
    (Finset.empty_subset _) (by simp [Tight,rankLoad,hzero]) (ht c).1
  choose n G hG using hg
  let D := Σ c : C, Fin (n c)
  let col (d : D) := d.1
  let gap (d : D) := G d.1 d.2
  let block (d : D) := (gap d).block
  let bRank (d : D) := rank (col d) (gap d).hi-rank (col d) (gap d).lo
  have hcover (c : C) (e : E) (he : e ∈ top c) : ∃ d : D, col d = c ∧ e ∈ block d := by
    obtain ⟨j,hj⟩ := (hG c).2.2 e (Finset.mem_sdiff.mpr ⟨he,Finset.not_mem_empty e⟩)
    exact ⟨⟨c,j⟩,rfl,hj⟩
  have hdis (a b : D) (hab : col a = col b) (hne : a ≠ b) : Disjoint (block a) (block b) := by
    obtain ⟨c,i⟩ := a
    obtain ⟨c',j⟩ := b
    change c=c' at hab
    subst c'
    exact (hG c).2.1 i j (fun h => by subst j; exact hne rfl)
  have hcovered (d : D) : block d ⊆ top (col d) := by
    exact Finset.sdiff_subset.trans ((hG d.1).1 d.2).2
  have hcnt : Fintype.card E ≤ Fintype.card D :=
    colored_chain_density x rank hx hpos hext hsubmod col
      (fun d => (gap d).lo) (fun d => (gap d).hi) top
      (fun d => (gap d).loTight) (fun d => (gap d).hiTight)
      (fun d => (gap d).loLeHi) (fun d => (gap d).saturated)
      (fun c => (ht c).2) hcover hdis
  have hMass (d : D) : rankLoad x (block d) = bRank d :=
    (tight_minor_feasible x (rank (col d)) (fun S => hx.2 (col d,S)) (hmono (col d))
      (gap d).lo (gap d).hi (gap d).loLeHi (gap d).loTight (gap d).hiTight).2
  have hRank (d : D) : 1 ≤ bRank d := by
    have hn : (block d).Nonempty := by
      by_contra! h
      have hback : (gap d).hi ⊆ (gap d).lo := by
        intro e he
        by_contra! hn
        exact h ⟨e,Finset.mem_sdiff.mpr ⟨he,hn⟩⟩
      exact (gap d).hiNeLo (Finset.Subset.antisymm hback (gap d).loLeHi)
    have hp : 0 < rankLoad x (block d) :=
      Finset.sum_pos (fun e _ => hpos e) hn
    rw [hMass] at hp
    exact Nat.succ_le_of_lt (by exact_mod_cast hp)
  let I := (Finset.univ : Finset E).filter
    (fun e => (∃ c, e ∉ top c) ∨ (∃ d : D, 2 ≤ bRank d ∧ e ∈ block d))
  have hb := tight_exception_budget x (fun e => (hpos e).le) block col top bRank hcnt
    hMass hRank hcovered hcover hdis
  refine ⟨top,n,G,I,ht,?_,?_,?_,hb.1,hb.2 I (fun e he => (Finset.mem_filter.mp he).2)⟩
  · intro c e he
    obtain ⟨j,hj⟩ := (hG c).2.2 e (Finset.mem_sdiff.mpr ⟨he,Finset.not_mem_empty e⟩)
    exact ⟨j,hj⟩
  · intro e
    simp only [I,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro (h|⟨⟨c,j⟩,h₁,h₂⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c,j,h₁,h₂⟩
    · rintro (h|⟨c,j,h₁,h₂⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨c,j⟩,h₁,h₂⟩
  · simpa only [D, Fintype.card_sigma,Fintype.card_fin] using hcnt

#print axioms exact_density_and_exceptional_support
end MatroidBounds
