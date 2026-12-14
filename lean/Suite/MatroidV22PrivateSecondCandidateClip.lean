import Suite.MatroidV22SparseMixedDirectRank
import Suite.MatroidV22SparseContractDirectSum
import Suite.MatroidV10SparseInsertionDomains

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B]

/-- Second clip for the one exceptional owner in Private Slots §6.
Ordinary contacts are paid explicitly outside the omitted group, while
only the selected candidate's actual exceptional incidences can cause
further exceptional clipping. -/
theorem private_second_candidate_exceptional_clip
    (part : C→E→B) (loc : C×B→Finset E→ℕ) (R : C→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p S,loc p S≤S.card)
    (ordinary : C×B→Prop) (a : E) (O : Finset E)
    (z : E→ℝ) (hz : ∀ e,0≤z e) (hFeas : ∀ c S,rankLoad z S≤R c S)
    (h : ℝ)
    (hInc : ((Finset.univ.filter (fun p : C×B => part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤h)
    (hOrdCost : rankLoad z ((Finset.univ\O).filter
      (fun e => ∃ c,part c e=part c a ∧ ordinary (c,part c a)))≤9*h) :
    ∃ y : E→ℝ, (∀ e,0≤y e ∧ y e≤z e) ∧
      (∀ c S,rankLoad y S≤finiteContractRank (R c) {a} S) ∧
      (∑ e∈Finset.univ\O,(z e-y e))≤10*h := by
  classical
  let con (e : E) := ∃ c,part c e=part c a ∧ ordinary (c,part c a)
  let w (e : E) := if con e then 0 else z e
  have hw (e : E) : 0≤w e ∧ w e≤z e := by by_cases h : con e <;> simp [w,h,hz]
  let dom (p : C×B) := Finset.univ.filter (fun e => part p.1 e=p.2 ∧ ¬ordinary p)
  let T := (Finset.univ : Finset (C×B)).filter (fun p => ¬ordinary p)
  have hLoc (c : C) (b : B) (S : Finset E) (hS : ∀ e∈S,part c e=b) :
      R c S=loc (c,b) S := direct_sum_same_part_rank (part c) (fun b => loc (c,b))
      (R c) (hR c) (fun b => h0 (c,b)) S b hS
  have hWFeas (p : C×B) (S : Finset E) (hS : S⊆dom p) :
      rankLoad w S≤finiteContractRank (loc p) ∅ S := by
    have hh : rankLoad z S≤loc p S := by
      have he := hLoc p.1 p.2 S (fun e he => (Finset.mem_filter.mp (hS he)).2.1)
      exact he ▸ hFeas _ S
    have hww := (Finset.sum_le_sum (s := S) (fun e _ => (hw e).2)).trans hh
    simpa [finiteContractRank,h0] using hww
  obtain ⟨y,hy,hNew,hCost⟩ := sparse_insertion_actual_domains T loc (fun _ => ∅)
    (fun p => ({a}:Finset E)∩dom p) dom hm hs hc w (fun e => (hw e).1) hWFeas
  have hCount :
      (∑ p∈T,((({a}:Finset E)∩dom p).card:ℝ)) =
      ((Finset.univ.filter (fun p : C×B => part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ) := by
    have hTot (p : C×B) : ((({a}:Finset E)∩dom p).card:ℝ)=if a∈dom p then 1 else 0 := by
      by_cases he : a∈dom p
      · rw [if_pos he,show (({a}:Finset E)∩dom p)={a} by ext e; simp [he]]
        simp
      · rw [if_neg he,show (({a}:Finset E)∩dom p)=∅ by
            ext e; simp only [Finset.mem_inter,Finset.mem_singleton,Finset.not_mem_empty,iff_false]
            exact fun h => he (h.1 ▸ h.2)]
        simp
    simp_rw [hTot]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have he : T.filter (fun p => a∈dom p)=
        Finset.univ.filter (fun p : C×B => part p.1 a=p.2 ∧ ¬ordinary p) := by
      ext p
      simp only [T,dom,Finset.mem_filter,Finset.mem_univ,true_and]
      tauto
    rw [he]
  have hClipGlobal : (∑ e : E,(w e-y e))≤h := by
    rw [Finset.sum_sub_distrib]
    exact hCost.trans (hCount.trans_le hInc)
  refine ⟨y,fun e => ⟨(hy e).1,(hy e).2.trans (hw e).2⟩,?_,?_⟩
  · intro c S
    rw [sparse_contract_direct_sum_exact part loc R hR hm {a} c S,
      ← sparse_direct_volume_partition (part c) y S,Nat.cast_sum]
    apply Finset.sum_le_sum
    intro b _
    let U := S.filter (fun e => part c e=b)
    let J := ({a}:Finset E).filter (fun e => part c e=b)
    change rankLoad y U≤finiteContractRank (loc (c,b)) J U
    by_cases ho : ordinary (c,b)
    · by_cases ha : part c a=b
      · have hZero : rankLoad y U=0 := Finset.sum_eq_zero (fun e he =>
          le_antisymm ((hy e).2.trans (by
            have hCon : con e := ⟨c,(Finset.mem_filter.mp he).2.trans ha.symm,by simpa [ha] using ho⟩
            simp [w,hCon])) (hy e).1)
        rw [hZero]
        positivity
      · have hJ : J=∅ := by ext e; simp [J, and_comm]; intro h; subst e; exact ha
        have he := hLoc c b U (fun e he => (Finset.mem_filter.mp he).2)
        have hDown : rankLoad y U≤rankLoad z U := Finset.sum_le_sum (fun e _ => (hy e).2.trans (hw e).2)
        rw [hJ]
        simpa [finiteContractRank,h0,← he] using hDown.trans (hFeas c U)
    · have hU : U⊆dom (c,b) := fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp he).2,ho⟩
      have hJ : ({a}:Finset E)∩dom (c,b)=J := by
        ext e
        simp [dom,J,ho]
      have hh := hNew (c,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩) U hU
      rw [Finset.empty_union,hJ] at hh
      exact hh
  · have hRound :
        (∑ e∈Finset.univ\O,(z e-y e))=
          (∑ e∈Finset.univ\O,(z e-w e))+(∑ e∈Finset.univ\O,(w e-y e)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    have hOrdZero : (∑ e∈Finset.univ\O,(z e-w e))=
        rankLoad z ((Finset.univ\O).filter con) := by
      rw [rankLoad,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      change z e - (if con e then 0 else z e) = (if con e then z e else 0)
      by_cases he : con e <;> simp [he]
    have hSub : (∑ e∈Finset.univ\O,(w e-y e))≤h :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ =>
        sub_nonneg.mpr (hy e).2)).trans hClipGlobal
    linarith only [hRound,hOrdZero,hSub,hOrdCost]

#print axioms private_second_candidate_exceptional_clip
end
end MatroidBounds
