import Suite.MatroidV10RefinementRealized
import Suite.MatroidV10ChainPartition
import Suite.MatroidV10RigidityTrace
import Suite.MatroidTightExceptionBudget

namespace MatroidBounds
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E]

/-- The exceptional-support inequality and the actual rank-one/exceptional
    direct-sum split simultaneously hold for the *same* original ranks at
    a refinement-minimal critical extreme point. -/
theorem structured_critical_decomposition_with_multiplicity
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (x : E → ℝ) (hx : x ∈ (commonRankSet r).extremePoints ℝ) (hpos : ∀ e, 0 < x e)
    (hMin : ∀ T : C → Finset E → ℕ, FiniteRankAxioms T → x ∈ commonRankSet T →
      (∀ c S, T c S = S.card → r c S = S.card) → T = r) :
    ∃ (I : Finset E) (top : C → Finset E) (n : C → ℕ) (part : ∀ c, E → Fin (n c+1))
      (localRank : ∀ c, Fin (n c+1) → Finset E → ℕ),
      (∀ c S, r c S = ∑ b : Fin (n c+1), localRank c b (S.filter (fun e => part c e=b))) ∧
      (∀ c b U, localRank c b U ≤ U.card) ∧
      (∀ c b, localRank c b ∅ = 0) ∧
      (∀ c b ⦃U W⦄, U ⊆ W → localRank c b U ≤ localRank c b W) ∧
      ∃ (block : (Σ c : C, Fin (n c)) → Finset E)
        (bRank : (Σ c : C, Fin (n c)) → ℕ),
        Function.Injective (traceLinear block) ∧
        (∀ d, block d = Finset.univ.filter (fun e => (part d.1 e).val = d.2.val)) ∧
        (∀ d, rankLoad x (block d) = bRank d ∧ 1 ≤ bRank d) ∧
        (∀ d, r d.1 (block d) = bRank d) ∧
        (∀ d, block d ⊆ top d.1) ∧
        (∀ c e, e∈top c → ∃ j, e∈block ⟨c,j⟩) ∧
        (∀ c i j, i≠j → Disjoint (block ⟨c,i⟩) (block ⟨c,j⟩)) ∧
        (∀ e, e∈I ↔ (∃ c, e∉top c) ∨ ∃ d, 2≤bRank d ∧ e∈block d) ∧
        (∀ c f, f ∉ I → ∃ j : Fin (n c), f ∈ block ⟨c,j⟩ ∧ bRank ⟨c,j⟩=1) := by
  classical
  have htop c := top_tight_exists x (r c) (hr.zero c) (hx.1.2 c) (hr.submod c)
  choose top htop using htop
  have hp c := ordered_saturated_tight_chain x (r c) ∅ (top c)
    (Finset.empty_subset _) (by simp [Tight,rankLoad,hr.zero c]) (htop c).1
  choose n P hp using hp
  have hq c := append_chain_and_partition x (r c) (n c) (P c) (hp c).1 (hp c).2.2.1 (hp c).2.2.2.1
  choose Q part hq using hq
  let localRank c (b : Fin (n c+1)) (S : Finset E) :=
    r c (Q c b.val ∪ S) - r c (Q c b.val)
  have hQ c {j : ℕ} (hj : j ≤ n c) : Q c j = P c j := (hq c).2.2.2.1 j hj
  have hTight c (b : Fin (n c+1)) : Tight x (r c) (Q c b.val) :=
    (hq c).2.2.2.2.1 _ (Nat.le_of_lt_succ b.isLt)
  have hPart c e : e ∈ Q c ((part c e).val+1) \ Q c (part c e).val :=
    ((hq c).2.2.2.2.2 e (part c e)).1 rfl
  have hOriginal := refinement_is_original_rank r hr x hx.1 hpos hMin
    (fun c => n c+1) Q (fun c => (hq c).1) part hPart hTight
  let D := Σ c : C, Fin (n c)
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
      (hy : RankFeasible (fun p : C × Finset E => p.2) (fun p => (r p.1 p.2 : ℝ)) y)
      (hz : RankFeasible (fun p : C × Finset E => p.2) (fun p => (r p.1 p.2 : ℝ)) z)
      (hm : ∀ e, x e = (y e+z e)/2) : y = x ∧ z = x := by
    apply hx.2 ⟨hy.1,fun c F => hy.2 (c,F)⟩ ⟨hz.1,fun c F => hz.2 (c,F)⟩
    refine ⟨(1/2:ℝ),(1/2:ℝ),by norm_num,by norm_num,by norm_num,?_⟩
    funext e
    change (1/2:ℝ)*y e+(1/2:ℝ)*z e=x e
    linarith only [hm e]
  have hinj : Function.Injective (traceLinear block) :=
    colored_chain_trace_injective x r ⟨hx.1.1,fun p => hx.1.2 p.1 p.2⟩ hpos hStrong hr.submod
      col lo hi top hLo hHi hLH hSat (fun c => (htop c).2) hCov hdis
  have hMass (d : D) : rankLoad x (block d) = bRank d :=
    (tight_minor_feasible x (r (col d)) (hx.1.2 _) (hr.mono (col d))
      (lo d) (hi d) (hLH d) (hLo d) (hHi d)).2
  have hRank (d : D) : 1 ≤ bRank d := by
    have hn : (block d).Nonempty := Finset.sdiff_nonempty.mpr (fun h =>
      hStrict d (Finset.Subset.antisymm h (hLH d)))
    have hp' : 0 < rankLoad x (block d) := Finset.sum_pos (fun e _ => hpos e) hn
    rw [hMass] at hp'
    exact Nat.succ_le_of_lt (by exact_mod_cast hp')
  let I := Finset.univ.filter (fun e => (∃ c, e ∉ top c) ∨
    (∃ d : D, 2 ≤ bRank d ∧ e ∈ block d))
  have hZ c j : localRank c j ∅=0 := by simp [localRank]
  refine ⟨I,top,n,part,localRank,hOriginal,?_,hZ,?_,block,bRank,hinj,?_,
    fun d => ⟨hMass d,hRank d⟩,?_,hRange,?_,?_,?_,?_⟩
  · intro c b U
    have h := rank_le_rank_add_card_extra (r c) (hr.step c) (Q c b.val) U
    exact Nat.sub_le_iff_le_add.mpr (by simpa [Nat.add_comm] using h)
  · intro c b U W h
    exact Nat.sub_le_sub_right (hr.mono c (Finset.union_subset_union (Finset.Subset.refl _) h)) _
  · rintro ⟨c,j⟩
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    let v : Fin (n c+1) := ⟨j.val,Nat.lt_succ_of_le j.isLt.le⟩
    change e ∈ Q c (j.val+1) \ Q c j.val ↔ (part c e).val = v.val
    rw [← Fin.ext_iff]
    exact ((hq c).2.2.2.2.2 e v).symm
  · rintro ⟨c,j⟩
    let a : Fin (n c+1) := ⟨j.val,Nat.lt_succ_of_le j.isLt.le⟩
    have hPart' (e : E) (he : e∈block ⟨c,j⟩) : part c e=a := ((hq c).2.2.2.2.2 e a).2 he
    rw [hOriginal]
    change (∑ b, localRank c b ((block ⟨c,j⟩).filter (fun e => part c e=b))) = bRank ⟨c,j⟩
    rw [Finset.sum_eq_single a]
    · have hFilter : (block ⟨c,j⟩).filter (fun e => part c e=a) = block ⟨c,j⟩ :=
        Finset.filter_eq_self.mpr hPart'
      rw [hFilter]
      have hUnion : Q c a.val ∪ block ⟨c,j⟩ = hi ⟨c,j⟩ := by
        change lo ⟨c,j⟩ ∪ (hi ⟨c,j⟩ \ lo ⟨c,j⟩) = hi ⟨c,j⟩
        exact Finset.union_sdiff_of_subset (hLH ⟨c,j⟩)
      exact congrArg (fun S => r c S-r c (lo ⟨c,j⟩)) hUnion
    · intro b _ hb
      have hEmpty : (block ⟨c,j⟩).filter (fun e => part c e=b)=∅ := by
        ext e
        simp only [Finset.not_mem_empty,iff_false]
        intro he
        obtain ⟨hm,heq⟩ := Finset.mem_filter.mp he
        exact hb (heq.symm.trans (hPart' e hm))
      rw [hEmpty,hZ]
    · simp
  · intro c e he
    obtain ⟨⟨cc,j⟩,hz,hm⟩ := hCov c e he
    change cc=c at hz
    subst cc
    exact ⟨j,hm⟩
  · intro c i j hne
    exact hdis ⟨c,i⟩ ⟨c,j⟩ rfl (fun h => hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  · intro e
    simp only [I,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  · intro c f hf
    have htop' : f ∈ top c := by
      apply Classical.byContradiction
      intro hn
      exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨c,hn⟩⟩)
    obtain ⟨d,hd,hfd⟩ := hCov c f htop'
    obtain ⟨cc,j⟩ := d
    change cc=c at hd
    subst cc
    refine ⟨j,hfd,le_antisymm ?_ (hRank ⟨c,j⟩)⟩
    apply le_of_not_gt
    intro hbad
    exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨⟨c,j⟩,hbad,hfd⟩⟩)

#print axioms structured_critical_decomposition_with_multiplicity
end
end MatroidBounds
