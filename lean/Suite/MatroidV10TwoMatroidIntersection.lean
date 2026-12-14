import Suite.MatroidV10CriticalRankSet
import Suite.MatroidV10CriticalFace
import Suite.MatroidV10ChainPartition
import Suite.MatroidColoredTraceDensity
import Suite.MatroidV10FractionalIntegerRows
import Suite.MatroidV10TwoMatroidTraceCount

namespace MatroidBounds
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Integrality for the intersection of two true finite rank polytopes.
    Each live tight block has at least two fractional columns. The two
    partitions can meet the dimension bound only when their complete
    color sums coincide, but then one row is redundant. -/
theorem two_matroid_extreme_is_integral (r : Bool → Finset E → ℕ)
    (h0 : ∀ c, r c ∅=0) (hCard : ∀ c S, r c S≤S.card)
    (hMono : ∀ c ⦃S T⦄, S⊆T → r c S≤r c T)
    (hSub : ∀ c S T, r c (S∪T)+r c (S∩T)≤r c S+r c T)
    (x : E → ℝ) (hx : x ∈ (commonRankSet r).extremePoints ℝ) :
    ∀ e, x e=0 ∨ x e=1 := by
  classical
  have htop c := top_tight_exists x (r c) (h0 c) (hx.1.2 c) (hSub c)
  choose top htop using htop
  have hp c := ordered_saturated_tight_chain x (r c) ∅ (top c)
    (Finset.empty_subset _) (by simp [Tight,rankLoad,h0 c]) (htop c).1
  choose n P hp using hp
  have hq c := append_chain_and_partition x (r c) (n c) (P c) (hp c).1 (hp c).2.2.1 (hp c).2.2.2.1
  choose Q part hq using hq
  have hQ c {j : ℕ} (hj : j ≤ n c) : Q c j = P c j := (hq c).2.2.2.1 j hj
  have hTight c (b : Fin (n c+1)) : Tight x (r c) (Q c b.val) :=
    (hq c).2.2.2.2.1 _ (Nat.le_of_lt_succ b.isLt)
  have hPart c e : e ∈ Q c ((part c e).val+1) \ Q c (part c e).val :=
    ((hq c).2.2.2.2.2 e (part c e)).1 rfl
  let D := Σ c : Bool, Fin (n c)
  let col (d : D) := d.1
  let lo (d : D) := Q d.1 d.2.val
  let hi (d : D) := Q d.1 (d.2.val+1)
  let block (d : D) := hi d \ lo d
  let bRank (d : D) := r (col d) (hi d)-r (col d) (lo d)
  have hCov c e (he : e ∈ top c) : ∃ d : D, col d = c ∧ e ∈ block d := by
    have hnot : (part c e).val ≠ n c := by
      intro h
      have hmem : e ∉ Q c (part c e).val := (Finset.mem_sdiff.mp (hPart c e)).2
      rw [h,hQ c le_rfl,(hp c).2.1] at hmem
      exact hmem he
    have hlt : (part c e).val < n c := by have h := (part c e).isLt; omega
    exact ⟨⟨c,⟨(part c e).val,hlt⟩⟩,rfl,hPart c e⟩
  have hdis (a b : D) (hc : col a = col b) (hne : a ≠ b) : Disjoint (block a) (block b) := by
    obtain ⟨c,i⟩ := a
    obtain ⟨cc,j⟩ := b
    change c=cc at hc
    subst cc
    apply Finset.disjoint_left.mpr
    intro e he₁ he₂
    have ha := ((hq c).2.2.2.2.2 e ⟨i.val,by omega⟩).2 he₁
    have hb := ((hq c).2.2.2.2.2 e ⟨j.val,by omega⟩).2 he₂
    exact hne (congrArg (Sigma.mk c) (Fin.ext (congrArg (fun a : Fin (n c+1) => a.val) (ha.symm.trans hb))))
  have hRange (d : D) : block d ⊆ top (col d) := by
    have hmon := (hq d.1).1 (show d.2.val+1 ≤ n d.1 by have h := d.2.isLt; omega)
    rw [hQ d.1 le_rfl,(hp d.1).2.1] at hmon
    exact Finset.sdiff_subset.trans hmon
  have hLo (d : D) : Tight x (r (col d)) (lo d) :=
    hTight d.1 ⟨d.2.val,Nat.lt_succ_of_le d.2.isLt.le⟩
  have hHi (d : D) : Tight x (r (col d)) (hi d) :=
    hTight d.1 ⟨d.2.val+1,Nat.succ_lt_succ d.2.isLt⟩
  have hLH (d : D) : lo d ⊆ hi d := (hq d.1).1 (Nat.le_succ _)
  have hGap (d : D) := (hp d.1).2.2.2.2.2 d.2.val d.2.isLt
  have hStrict (d : D) : hi d ≠ lo d := by
    dsimp [hi,lo]
    rw [hQ _ (by have h := d.2.isLt; omega),hQ _ d.2.isLt.le]
    exact (hGap d).1
  have hSat (d : D) (A : Finset E) (ht : Tight x (r (col d)) A) (hl : lo d ⊆ A) (hh : A ⊆ hi d) :
      A = lo d ∨ A = hi d := by
    have h₁ := hQ d.1 d.2.isLt.le
    have h₂ := hQ d.1 (show d.2.val+1 ≤ n d.1 by have h := d.2.isLt; omega)
    simpa [lo,hi,h₁,h₂] using (hGap d).2 A ht (h₁ ▸ hl) (h₂ ▸ hh)
  have hStrong (y z : E → ℝ)
      (hy : RankFeasible (fun p : Bool × Finset E => p.2) (fun p => (r p.1 p.2 : ℝ)) y)
      (hz : RankFeasible (fun p : Bool × Finset E => p.2) (fun p => (r p.1 p.2 : ℝ)) z)
      (hm : ∀ e, x e = (y e+z e)/2) : y = x ∧ z = x := by
    apply hx.2 ⟨hy.1,fun c F => hy.2 (c,F)⟩ ⟨hz.1,fun c F => hz.2 (c,F)⟩
    refine ⟨(1/2:ℝ),(1/2:ℝ),by norm_num,by norm_num,by norm_num,?_⟩
    funext e
    change (1/2:ℝ)*y e+(1/2:ℝ)*z e=x e
    linarith only [hm e]
  let live (e : E) := 0<x e ∧ x e<1
  let X := {e : E // live e}
  let K := {j : D // ∃ e∈block j, live e}
  let rows (j : K) : Finset X := (block j.val).subtype live
  have hCoord (e : E) : 0≤x e ∧ x e≤1 := by
    have hh := hx.1.2 false {e}
    have hOne : (r false {e}:ℝ)≤1 := by exact_mod_cast (show r false {e}≤1 by simpa using hCard false {e})
    exact ⟨hx.1.1 e,(show x e≤r false {e} by simpa [rankLoad] using hh).trans hOne⟩
  have hMin' (j : K) : 2≤(rows j).card := by
    have hMass : rankLoad x (block j.val)=bRank j.val :=
      (tight_minor_feasible x (r (col j.val)) (hx.1.2 _) (hMono (col j.val))
        (lo j.val) (hi j.val) (hLH j.val) (hLo j.val) (hHi j.val)).2
    obtain ⟨e,he,hl⟩ := j.property
    have hh := integer_mass_row_has_no_single_fractional (block j.val) x hCoord (bRank j.val) hMass
      ⟨e,Finset.mem_filter.mpr ⟨he,hl⟩⟩
    let v : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
    have hSet : (rows j).map v = (block j.val).filter live := by
      ext e
      constructor
      · intro he
        obtain ⟨f,hf,hfe⟩ := Finset.mem_map.mp he
        change f.val=e at hfe
        exact Finset.mem_filter.mpr ⟨hfe ▸ Finset.mem_subtype.mp hf,hfe ▸ f.property⟩
      · intro he
        obtain ⟨hb,hl⟩ := Finset.mem_filter.mp he
        exact Finset.mem_map.mpr ⟨⟨e,hl⟩,Finset.mem_subtype.mpr hb,rfl⟩
    rw [← Finset.card_map v,hSet]
    exact hh
  have hDis' (i j : K) (hc : col i.val=col j.val) (hne : i≠j) : Disjoint (rows i) (rows j) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact Finset.disjoint_left.mp (hdis i.val j.val hc (fun h => hne (Subtype.ext h)))
      ((Finset.mem_subtype.mp he)) ((Finset.mem_subtype.mp hf))
  have hReconstruct (c : Bool) (A : Finset E) (hA : Tight x (r c) A) :
      ∃ J : Finset D, A=J.biUnion block ∧ Set.PairwiseDisjoint (↑J : Set D) block := by
    let J := (Finset.univ : Finset D).filter (fun j => col j=c ∧ block j⊆A)
    refine ⟨J,?_,?_⟩
    · ext e
      constructor
      · intro he
        obtain ⟨j,hj,hm⟩ := hCov c e ((htop c).2 A hA he)
        have ht : Tight x (r (col j)) A := by rwa [hj]
        have hh := tight_cover_no_partial_trace x (r (col j)) (hx.1.2 (col j))
          (hSub (col j)) (lo j) (hi j) A (hLH j) (hLo j) (hHi j) ht (hSat j)
        have hs : block j⊆A := hh.resolve_right (fun h => Finset.disjoint_left.mp h hm he)
        exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hs⟩,hm⟩
      · intro he
        obtain ⟨j,hj,hme⟩ := Finset.mem_biUnion.mp he
        exact (Finset.mem_filter.mp hj).2.2 hme
    · intro a ha b hb hn
      exact hdis a b ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm) hn
  have hTrace' : Function.Injective (traceLinear rows) := by
    intro a b hab
    let lift (e : E) : ℝ := if h : live e then a ⟨e,h⟩-b ⟨e,h⟩ else 0
    have hSupp (e : E) (he : lift e≠0) : 0<x e := by
      by_cases h : live e
      · exact h.1
      · exact False.elim (he (dif_neg h))
    have hRow0 (j : D) : rankLoad lift (block j)=0 := by
      by_cases hn : ∃ e∈block j, live e
      · let k : K := ⟨j,hn⟩
        have hh := congrFun hab k
        change rankLoad a (rows k)=rankLoad b (rows k) at hh
        have hsum (f : X → ℝ) :
            rankLoad f (rows k) = ∑ e ∈ block j, if h : live e then f ⟨e,h⟩ else 0 := by
          let L (e : E) := if h : live e then f ⟨e,h⟩ else 0
          have hL : rankLoad f (rows k) = ∑ e ∈ rows k,L e.val := by
            apply Finset.sum_congr rfl
            intro e _
            simp [L,e.property]
          rw [hL]
          unfold rows
          rw [Finset.sum_subtype_eq_sum_filter,Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : live e <;> simp [L,he]
        rw [hsum,hsum] at hh
        unfold rankLoad
        rw [← sub_eq_zero,← Finset.sum_sub_distrib] at hh
        rw [← hh]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : live e <;> simp [lift,he]
      · apply Finset.sum_eq_zero
        intro e he
        exact dif_neg (fun h => hn ⟨e,he,h⟩)
    have hKer (i : Bool × Finset E) (hi : rankLoad x i.2 = (r i.1 i.2 : ℝ)) :
        rankLoad lift i.2=0 := by
      obtain ⟨J,hJ,hDis⟩ := hReconstruct i.1 i.2 hi
      unfold rankLoad
      rw [hJ,Finset.sum_biUnion hDis]
      exact Finset.sum_eq_zero (fun j _ => hRow0 j)
    have hh := active_rank_rows_zero_kernel (fun i : Bool × Finset E => i.2)
      (fun i => (r i.1 i.2:ℝ)) x ⟨hx.1.1,fun i => hx.1.2 i.1 i.2⟩ hStrong lift hSupp hKer
    funext e
    have h := congrFun hh e.val
    simpa only [lift,dif_pos e.property,Pi.zero_apply,sub_eq_zero] using h
  have hEmpty : Fintype.card X=0 := two_colors_no_fractional_trace rows (fun j => col j.val) hMin' hDis' hTrace'
  intro e
  by_cases h : x e=0
  · exact Or.inl h
  · refine Or.inr (le_antisymm (hCoord e).2 ?_)
    apply le_of_not_gt
    intro ht
    have hX : Nonempty X := ⟨⟨e,lt_of_le_of_ne (hCoord e).1 (Ne.symm h),ht⟩⟩
    exact (Nat.ne_of_gt (Fintype.card_pos_iff.mpr hX)) hEmpty

/-- Finite two-matroid integrality in exact probability-law form. -/
theorem two_matroid_common_rank_law (r : Bool → Finset E → ℕ)
    (h0 : ∀ c, r c ∅=0) (hCard : ∀ c S, r c S≤S.card)
    (hMono : ∀ c ⦃S T⦄, S⊆T → r c S≤r c T)
    (hSub : ∀ c S T, r c (S∪T)+r c (S∩T)≤r c S+r c T)
    (x : E → ℝ) (hx : x∈commonRankSet r) :
    x∈Critical.LawHull (commonRankIndependent r) := by
  classical
  apply Classical.byContradiction
  intro hn
  have hf : ∃ y∈commonRankSet r, (fun e => y e/(1:ℝ))∉Critical.LawHull (commonRankIndependent r) :=
    ⟨x,hx,by simpa using hn⟩
  obtain ⟨y,hy,hyN⟩ := commonRankSet_extreme_failure r hCard 1 hf
  let S := Finset.univ.filter (fun e => y e=1)
  have hi := two_matroid_extreme_is_integral r h0 hCard hMono hSub y hy
  have hInd : commonRankIndependent r S := by
    intro c
    apply le_antisymm (hCard c S)
    have h : rankLoad y S=(S.card:ℝ) := by
      calc
        rankLoad y S = ∑ e ∈ S,(1:ℝ) :=
          Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2)
        _ = _ := by simp
    have hh := hy.1.2 c S
    rw [h] at hh
    exact_mod_cast hh
  have hEq : y=Critical.indicatorReal S := by
    funext e
    rcases hi e with h|h <;> simp [Critical.indicatorReal,S,h]
  apply hyN
  simpa only [div_one, hEq] using Critical.real_indicator_mem_hull _ S hInd

#print axioms two_matroid_extreme_is_integral
#print axioms two_matroid_common_rank_law
end
end MatroidBounds
