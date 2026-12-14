import Suite.MatroidV22RainbowDenseRows
import Suite.MatroidV10RefinementRealized
import Suite.MatroidV10ChainPartition
import Suite.MatroidColoredTraceDensity
import Suite.MatroidTightExceptionBudget

namespace MatroidBounds
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E]

/-- A nonempty positive extreme point cannot have all coordinates
strictly below 1/(k−1), by the colored tight-row dimension argument. -/
theorem sparse_rainbow_extreme_not_all_small [Nonempty E]
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (hC : 2≤Fintype.card C)
    (x : E→ℝ) (hx : x∈(commonRankSet r).extremePoints ℝ) (hpos : ∀ e,0<x e)
    (hSmall : ∀ e,x e<1/((Fintype.card C:ℝ)-1)) : False := by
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
  have hSize (d : D) : Fintype.card C≤(block d).card := by
    apply Nat.le_of_not_gt
    intro hn
    have hn' : ((block d).card:ℝ)≤(Fintype.card C:ℝ)-1 := by
      have hh : (block d).card+1≤Fintype.card C := by omega
      have hh' : ((block d).card:ℝ)+1≤Fintype.card C := by exact_mod_cast hh
      linarith only [hh']
    have hd : 0<(Fintype.card C:ℝ)-1 := by
      have hh : (2:ℝ)≤Fintype.card C := by exact_mod_cast hC
      linarith
    have hN : (block d).Nonempty := Finset.sdiff_nonempty.mpr (fun h =>
      hStrict d (Finset.Subset.antisymm h (hLH d)))
    have hlt := Finset.sum_lt_sum_of_nonempty hN (fun e _ => hSmall e)
    have hle : (∑ _e∈block d,(1:ℝ)/((Fintype.card C:ℝ)-1))≤1 := by
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one_div]
      exact (div_le_iff₀ hd).mpr (by simpa using hn')
    have hi : 1≤rankLoad x (block d) := (by exact_mod_cast hRank d : (1:ℝ)≤bRank d).trans_eq (hMass d).symm
    exact (not_lt_of_ge hi) (hlt.trans_le hle)
  exact sparse_rainbow_dense_rows_not_injective block col hC hdis hSize hinj

#print axioms sparse_rainbow_extreme_not_all_small
end
end MatroidBounds
