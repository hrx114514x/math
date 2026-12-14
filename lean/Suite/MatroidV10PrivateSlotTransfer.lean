import Suite.MatroidV10PrivateDeletionBudget
import Suite.MatroidV10PrivateHallTransfer

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E V G : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype V] [DecidableEq V]
  [Fintype G] [DecidableEq G]

/-- Exact private-slot marginal transfer in the slot representation.
    The only geometric premise is private ownership of occupied slots.
    It constructs the deletion law and real weighted Hall choice law. -/
theorem private_slot_marginal_transfer
    (r : Finset V → ℕ) (h0 : r ∅=0) (hCard : ∀ A,r A≤A.card)
    (hMono : ∀ ⦃A B⦄, A⊆B → r A≤r B)
    (hSub : ∀ A B,r (A∪B)+r (A∩B)≤r A+r B)
    (group : E → G) (owner : V → G) (edge : E → Finset V)
    (hOwn : ∀ e v, v∈edge e → owner v=group e)
    (x : E → ℝ) (hx : ∀ e,0≤x e) (c R : ℝ)
    (hR : 0<R) (hcr : 2*c+1/R≤1)
    (hGroup : ∀ g, rankLoad x (Finset.univ.filter (fun e => group e=g))≤R)
    (p : V → ℝ) (hp : ∀ v,p v=rankLoad x (Finset.univ.filter (fun e => v∈edge e)))
    (hpFeas : ∀ A,rankLoad p A≤r A)
    (hSlack : ∀ e, (∑ v ∈ edge e, (1-p v))≤c) :
    (fun e => x e/R)∈Critical.LawHull (fun S =>
      r (S.biUnion edge)=(S.biUnion edge).card ∧
      ∀ g, (S.filter (fun e => group e=g)).card≤1) := by
  classical
  let Gset (g : G) := (Finset.univ : Finset E).filter (fun e => group e=g)
  let Vset (g : G) := (Finset.univ : Finset V).filter (fun v => owner v=g)
  have hp0 (v : V) : 0≤p v := by rw [hp]; exact Finset.sum_nonneg (fun e _ => hx e)
  obtain ⟨q,μ,hq,hlaw,hMarg⟩ := private_weighted_deletion_budget r h0 hCard hMono hSub owner p hp0 hpFeas
  let av (D : Finset V) (e : E) : Prop := μ D=0 ∨ Disjoint (edge e) D
  have hC (g : G) : rankLoad (fun v => p v*(1-p v)) (Vset g) ≤ c*rankLoad x (Gset g) := by
    have hLoad (v : V) (hv : v∈Vset g) :
        p v = ∑ e ∈ Gset g,if v∈edge e then x e else 0 := by
      have hg : owner v=g := (Finset.mem_filter.mp hv).2
      have hEq : Finset.univ.filter (fun e => v∈edge e)=
          (Gset g).filter (fun e => v∈edge e) := by
        ext e
        constructor
        · intro he
          have hv' := (Finset.mem_filter.mp he).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hOwn e v hv').symm.trans hg⟩,hv'⟩
        · intro he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
      rw [hp,hEq,rankLoad,Finset.sum_filter]
    have hEq : rankLoad (fun v => p v*(1-p v)) (Vset g) =
        ∑ e ∈ Gset g,x e*(∑ v ∈ edge e,(1-p v)) := by
      unfold rankLoad
      have hTot : (∑ v ∈ Vset g,p v*(1-p v)) =
          ∑ v ∈ Vset g,∑ e ∈ Gset g,(if v∈edge e then x e else 0)*(1-p v) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [hLoad v hv,Finset.sum_mul]
      rw [hTot,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mul_sum]
      have hS : (Vset g).filter (fun v => v∈edge e)=edge e := by
        ext v
        simp only [Vset,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun h => h.2,fun h => ⟨(hOwn e v h).trans (Finset.mem_filter.mp he).2,h⟩⟩
      conv_rhs => rw [← hS,Finset.sum_filter]
      simp only [ite_mul,zero_mul]
    rw [hEq,rankLoad,Finset.mul_sum]
    exact Finset.sum_le_sum (fun e _ => by
      have h := mul_le_mul_of_nonneg_left (hSlack e) (hx e)
      simpa [mul_comm] using h)
  have hc0 : 0≤c := by
    let e : E := Classical.choice inferInstance
    apply le_trans _ (hSlack e)
    apply Finset.sum_nonneg
    intro v _
    have hh := hpFeas {v}
    have h1 : (r {v}:ℝ)≤1 := by exact_mod_cast (show r {v}≤1 by simpa using hCard {v})
    exact sub_nonneg.mpr ((by simpa [rankLoad] using hh : p v≤r {v}).trans h1)
  have hLoss (D : Finset V) (g : G) :
      rankLoad x ((Gset g).filter (fun e => ¬av D e))≤1+c*R := by
    by_cases hD : 0<μ D
    · have hDel := (hlaw.2.2 D hD).2 g
      have hEach (e : E) (he : e∈Gset g) :
          (if ¬av D e then x e else 0) ≤
          ∑ v ∈ D.filter (fun v => owner v=g),if v∈edge e then x e else 0 := by
        by_cases h : av D e
        · simp only [not_true_eq_false,h,if_false]
          exact Finset.sum_nonneg (fun v _ => by by_cases hv : v∈edge e <;> simp [hv,hx])
        · have hHit : ¬Disjoint (edge e) D := fun hd => h (Or.inr hd)
          obtain ⟨v,hve,hvD⟩ := Finset.not_disjoint_iff.mp hHit
          have hvG : owner v=g := (hOwn e v hve).trans (Finset.mem_filter.mp he).2
          have hv : v∈D.filter (fun v => owner v=g) := Finset.mem_filter.mpr ⟨hvD,hvG⟩
          have h1 := Finset.single_le_sum (s := D.filter (fun v => owner v=g))
            (f := fun v => if v∈edge e then x e else 0)
            (fun v _ => by by_cases hv : v∈edge e <;> simp [hv,hx]) hv
          simpa [h,hve] using h1
      have hh := Finset.sum_le_sum (s := Gset g) hEach
      rw [← Finset.sum_filter,Finset.sum_comm] at hh
      have hPr :
          (∑ v ∈ D.filter (fun v => owner v=g), ∑ e ∈ Gset g,if v∈edge e then x e else 0) ≤
            rankLoad p (D.filter (fun v => owner v=g)) := by
        apply Finset.sum_le_sum
        intro v _
        rw [hp,← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩)
          (fun e _ _ => hx e)
      exact hh.trans (hPr.trans (hDel.trans (add_le_add_left ((hC g).trans
        (mul_le_mul_of_nonneg_left (hGroup g) hc0)) _)))
    · have h0D : μ D=0 := le_antisymm (le_of_not_gt hD) (hlaw.1 D)
      have he : (Gset g).filter (fun e => ¬av D e)=∅ := by ext e; simp [av,h0D]
      rw [he]
      simp only [rankLoad,Finset.sum_empty]
      exact add_nonneg zero_le_one (mul_nonneg hc0 hR.le)
  have hAvail (e : E) : 1-c≤∑ D ∈ Finset.univ.filter (fun D => av D e),μ D := by
    have hOne (D : Finset V) : (if ¬av D e then μ D else 0) ≤
        ∑ v ∈ edge e,if v∈D then μ D else 0 := by
      by_cases h : av D e
      · simp only [h,not_true_eq_false,if_false]
        exact Finset.sum_nonneg (fun v _ => by by_cases ht : v∈D <;> simp [ht,hlaw.1 D])
      · obtain ⟨v,hve,hvD⟩ := Finset.not_disjoint_iff.mp (fun hd => h (Or.inr hd))
        have hh := Finset.single_le_sum (s := edge e) (f := fun v => if v∈D then μ D else 0)
          (fun v _ => by by_cases hv : v∈D <;> simp [hv,hlaw.1 D]) hve
        simpa [h,hvD] using hh
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset V))) (fun D _ => hOne D)
    rw [← Finset.sum_filter,Finset.sum_comm] at hh
    change (∑ D ∈ Finset.univ.filter (fun D => ¬av D e),μ D) ≤ ∑ v ∈ edge e,Critical.marginal μ v at hh
    simp_rw [hMarg] at hh
    have hUp := (Finset.sum_le_sum (s := edge e) (fun v _ => (hq v).2)).trans (hSlack e)
    have hTotal := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset V)))
      (p := fun D => av D e) (f := μ)
    rw [hlaw.2.1] at hTotal
    linarith only [hh,hUp,hTotal]
  apply private_group_hall_transfer (fun e => x e/R) (fun e => div_nonneg (hx e) hR.le) group
    μ hlaw.1 hlaw.2.1 av
  · intro o ho S hUse hOne
    have hSubSet : S.biUnion edge ⊆ Finset.univ\o := by
      intro v hv
      obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
      have hDis := (hUse e he).resolve_left ho.ne'
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => Finset.disjoint_left.mp hDis hve h⟩
    have hComp := (hlaw.2.2 o ho).1
    have hStep (A : Finset V) (v : V) : r (insert v A)≤r A+1 := by
      have hh := hSub A {v}
      have hs : r {v}≤1 := by simpa using hCard {v}
      have hu : A∪{v}=insert v A := by ext w; simp [or_comm]
      rw [hu] at hh
      omega
    have hh := rank_le_rank_add_card_extra r hStep (S.biUnion edge) ((Finset.univ\o)\S.biUnion edge)
    have hu : S.biUnion edge∪((Finset.univ\o)\S.biUnion edge)=Finset.univ\o :=
      Finset.union_sdiff_of_subset hSubSet
    rw [hu,Finset.card_sdiff hSubSet,hComp] at hh
    have hCount := Finset.card_le_card hSubSet
    exact ⟨le_antisymm (hCard _) (by omega),hOne⟩
  · intro g A hA
    have hh := private_availability_hall_real (Gset g) x μ av c R (fun e _ => hx e)
      hlaw.1 hlaw.2.1 hR hcr (hGroup g) (fun D => hLoss D g)
      (fun e _ => hAvail e) A hA
    simp only [rankLoad,Finset.sum_div,Finset.sum_filter] at hh
    change (∑ e ∈ A,x e/R) ≤ _
    exact hh.trans_eq (Finset.sum_congr rfl (fun o _ => by
      by_cases h : ∃ e∈A,av o e
      · rw [if_pos h,if_pos h]
      · rw [if_neg h,if_neg h]))

#print axioms private_slot_marginal_transfer
end
end MatroidBounds
