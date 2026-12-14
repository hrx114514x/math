import Suite.MatroidV22RainbowExcludedColors
import Suite.MatroidV22RainbowReciprocalIncidence
import Suite.MatroidV22SparseOrdinaryProjection

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- The actual per-group rank-transfer inequality (5) of the early
sparse and rainbow manuscripts. The omitted designated color cannot
contain a residual meeting with an unblocked anchored candidate. -/
theorem sparse_rainbow_actual_group_transfer
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (h0 : ∀ p,loc p ∅=0)
    (P S : Finset E) (hPS : P⊆S) (f : E) (j : C)
    (hOrd : ∀ T,(∀ e∈T,part j e=part j f) → loc (j,part j f) T≤1)
    (hf : ∀ c,finiteContractRank (r c) P {f}=1)
    (Q A : Finset E) (hA : A⊆Q) (hfQ : f∉Q)
    (hAnch : ∀ a∈A,part j a=part j f)
    (hFree : ∀ a∈A,∀ c,c≠j → a∉actualRankClosure (r c) S)
    (z x : E→ℝ) (hz : ∀ e,0≤z e ∧ z e≤x e)
    (hAne : A.Nonempty)
    (hX : ∀ c T,rankLoad x T≤r c T)
    (hFeas : ∀ c T,(∀ e∈T,finiteContractRank (r c) P {e}=1) →
      rankLoad z T≤finiteContractRank (r c) P T)
    (hOut : ∀ e∈Q,∀ c,finiteContractRank (r c) P {e}=1)
    (pick : E→C)
    (hPick : ∀ e∈Q,e∈actualRankClosure (r (pick e)) S ∧
      finiteContractRank (r (pick e)) P {e,f}≤1)
    (hMeet : ∀ a∈A,∀ b∈Q,∃ c,finiteContractRank (r c) P {a,b}≤1)
    (d : ℕ) (hd : 1<d) (hK : Fintype.card C=d+1) :
    x f+rankLoad z Q≤(d:ℝ)+(d:ℝ)/((d:ℝ)-1)*(x f-1/(d:ℝ))+
      (d:ℝ)/((d:ℝ)-1)*(1-x f-rankLoad z A) := by
  classical
  let U := Q.filter (fun e => part j e=part j f)
  let F := Q \ U
  have hAU : A⊆U := fun e he => Finset.mem_filter.mpr ⟨hA he,hAnch e he⟩
  have hF (b : E) (hb : b∈F) : b∈Q ∧ part j b≠part j f := by
    obtain ⟨hq,hn⟩ := Finset.mem_sdiff.mp hb
    exact ⟨hq,fun h => hn (Finset.mem_filter.mpr ⟨hq,h⟩)⟩
  have hPickN (b : E) (hb : b∈F) : pick b≠j := by
    intro hh
    have hp := (hPick b (hF b hb).1).2
    rw [hh] at hp
    have ht := sparse_rainbow_distinct_parts_after_contraction r part loc hR hm j P b f
      (hF b hb).2 (hOut b (hF b hb).1 j) (hf j)
    omega
  have hCost : x f+rankLoad z U≤1 := by
    have hu : U⊆Q := Finset.filter_subset _ _
    have he : rankLoad x (insert f U)=x f+rankLoad x U :=
      Finset.sum_insert (fun hh => hfQ (hu hh))
    have hloc : ∀ e∈insert f U,part j e=part j f := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · rfl
      · exact (Finset.mem_filter.mp he).2
    have hR' := (direct_sum_same_part_rank (part j) (fun b => loc (j,b)) (r j) (hR j)
      (fun b => h0 (j,b)) _ _ hloc).trans_le (hOrd _ hloc)
    have h := (hX j (insert f U)).trans (show (r j (insert f U):ℝ)≤1 by exact_mod_cast hR')
    rw [he] at h
    have hZU := Finset.sum_le_sum (s := U) (fun e _ => (hz e).2)
    change rankLoad z U≤rankLoad x U at hZU
    linarith only [h,hZU]
  have hA1 : rankLoad z A≤1 := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := z) hAU (fun e _ _ => (hz e).1)
    have hxf := (hz f).1.trans (hz f).2
    change rankLoad z A≤rankLoad z U at hh
    linarith only [hCost,hh,hxf]
  obtain ⟨V,hFV,hDV,ed,col,hMatch,hCards,hInter,hCap⟩ :=
    sparse_literal_residual_slot_atlas r hr P z hFeas
  letI : Fintype V := hFV
  letI : DecidableEq V := hDV
  let cut (e : E) := (ed e).filter (fun v => col v≠j ∧ (e∈A ∨ col v≠pick e))
  have hC (e : E) (he : e∈Q) : (ed e).card=d+1 := by
    rw [hCards,Finset.filter_eq_self.mpr (fun c _ => hOut e he c),Finset.card_univ,hK]
  have hCutA (a : E) (ha : a∈A) : (cut a).card=d := by
    obtain ⟨v,hv,hUnique⟩ := (hMatch a j).mpr (hOut a (hA ha) j)
    have he : cut a=(ed a).erase v := by
      ext w
      simp only [cut,Finset.mem_filter,Finset.mem_erase,ha,true_or,and_true]
      constructor
      · intro h
        exact ⟨fun hh => h.2 (hh.symm ▸ hv.2),h.1⟩
      · intro h
        exact ⟨h.2,fun hj => h.1 (hUnique w ⟨h.2,hj⟩)⟩
    rw [he,Finset.card_erase_of_mem hv.1,hC a (hA ha)]
    omega
  have hCutF (b : E) (hb : b∈F) : ((cut b).card:ℝ)≤(d:ℝ)-1 := by
    have hB := (hF b hb).1
    obtain ⟨v,hv,_⟩ := (hMatch b j).mpr (hOut b hB j)
    obtain ⟨w,hw,_⟩ := (hMatch b (pick b)).mpr (hOut b hB (pick b))
    have hn : w≠v := fun h => hPickN b hb (hw.2.symm.trans (h ▸ hv.2))
    have hNotA : b∉A := fun he => (Finset.mem_sdiff.mp hb).2 (hAU he)
    have hSub : cut b⊆((ed b).erase v).erase w := by
      intro a ha
      obtain ⟨h,ha1,ha2⟩ := Finset.mem_filter.mp ha
      have ha3 := ha2.resolve_left hNotA
      exact Finset.mem_erase.mpr ⟨fun he => ha3 (he.symm ▸ hw.2),
        Finset.mem_erase.mpr ⟨fun he => ha1 (he.symm ▸ hv.2),h⟩⟩
    have hle := Finset.card_le_card hSub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hn,hw.1⟩),
      Finset.card_erase_of_mem hv.1,hC b hB] at hle
    have hD : (cut b).card+1≤d := by omega
    have hD' : ((cut b).card:ℝ)+1≤d := by exact_mod_cast hD
    linarith
  have hCutInt (a : E) (ha : a∈A) (b : E) (hb : b∈F) : ¬Disjoint (cut a) (cut b) := by
    obtain ⟨c,hc⟩ := hMeet a ha b (hF b hb).1
    have hC₀ : c≠j := by
      intro he
      subst c
      have hp : part j a≠part j b := fun hh => (hF b hb).2 (hh.symm.trans (hAnch a ha))
      have ht := sparse_rainbow_distinct_parts_after_contraction r part loc hR hm j P a b hp
        (hOut a (hA ha) j) (hOut b (hF b hb).1 j)
      omega
    have hC₁ : c≠pick b := by
      intro he
      subst c
      exact sparse_rainbow_blocked_free_distinct_residual (r (pick b)) (hr.mono _) (hr.submod _)
        P S hPS a b (hPick b (hF b hb).1).1 (hFree a ha _ (hPickN b hb))
        (hOut b (hF b hb).1 _) hc
    obtain ⟨v,hva,hvb,hcol⟩ := (hInter a b c).mpr ⟨hOut a (hA ha) c,hOut b (hF b hb).1 c,hc⟩
    intro hh
    exact Finset.disjoint_left.mp hh
      (Finset.mem_filter.mpr ⟨hva,hcol.symm ▸ hC₀,Or.inl ha⟩)
      (Finset.mem_filter.mpr ⟨hvb,hcol.symm ▸ hC₀,Or.inr (hcol.symm ▸ hC₁)⟩)
  have hCutCap (v : V) : rankLoad z (A.filter (fun e => v∈cut e))+
      rankLoad z (F.filter (fun e => v∈cut e))≤1 := by
    have hD : Disjoint A F := Finset.disjoint_left.mpr (fun a ha hf => (Finset.mem_sdiff.mp hf).2 (hAU ha))
    have hD' := Finset.disjoint_filter_filter (p := fun e => v∈cut e) (q := fun e => v∈cut e) hD
    have hSub : A.filter (fun e => v∈cut e)∪F.filter (fun e => v∈cut e)⊆
        Finset.univ.filter (fun e => v∈ed e) := by
      intro e he
      rcases Finset.mem_union.mp he with he|he <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp he).2).1⟩
    change (∑ e∈A.filter (fun e => v∈cut e),z e)+(∑ e∈F.filter (fun e => v∈cut e),z e)≤1
    rw [← Finset.sum_union hD']
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => (hz e).1)).trans (hCap v)
  have hd' : (1:ℝ)<d := by exact_mod_cast hd
  have hRec : rankLoad z A+rankLoad z F≤(d:ℝ)-rankLoad z A/((d:ℝ)-1) := by
    by_cases hL : 0<rankLoad z A
    · by_cases hM : 0<rankLoad z F
      · let A' := A.filter (fun e => 0<z e)
        have hSub : A'⊆A := Finset.filter_subset _ _
        have hSame : rankLoad z A'=rankLoad z A := Finset.sum_subset hSub (fun a ha hn =>
          le_antisymm (le_of_not_gt (fun hp => hn (Finset.mem_filter.mpr ⟨ha,hp⟩))) (hz a).1)
        have hh := sparse_rainbow_reciprocal_incidence A' F cut z d hd
          (fun a ha => (Finset.mem_filter.mp ha).2) (fun e _ => (hz e).1)
          (fun a ha => hCutA a (hSub ha)) hCutF
          (fun v => (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ hSub) (fun e _ _ => (hz e).1)) _).trans (hCutCap v))
          (fun a ha b hb => hCutInt a (hSub ha) b hb) (hSame.symm ▸ hL) hM
        rwa [hSame] at hh
      · have hM0 : rankLoad z F=0 := le_antisymm (le_of_not_gt hM)
          (Finset.sum_nonneg (fun e _ => (hz e).1))
        have hD : (2:ℝ)≤d := by exact_mod_cast (show 2≤d by omega)
        have hDiv : rankLoad z A/((d:ℝ)-1)≤1 := by
          apply (div_le_iff₀ (by linarith)).mpr
          linarith
        linarith only [hA1,hM0,hD,hDiv]
    · have hL0 : rankLoad z A=0 := le_antisymm (le_of_not_gt hL)
        (Finset.sum_nonneg (fun e _ => (hz e).1))
      obtain ⟨a,ha⟩ := hAne
      let hit (v : V) := F.filter (fun e => v∈cut e)
      have hCover : F⊆(cut a).biUnion hit := by
        intro e he
        obtain ⟨v,hva,hve⟩ := Finset.not_disjoint_iff.mp (hCutInt a ha e he)
        exact Finset.mem_biUnion.mpr ⟨v,hva,Finset.mem_filter.mpr ⟨he,hve⟩⟩
      have hBudget (v : V) : rankLoad z (hit v)≤1 :=
        le_trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun e _ => (hz e).1))) (hCutCap v)
      have hBound : rankLoad z F≤d := calc
        _ ≤ rankLoad z ((cut a).biUnion hit) := Finset.sum_le_sum_of_subset_of_nonneg hCover (fun e _ _ => (hz e).1)
        _ ≤ ∑ v∈cut a,rankLoad z (hit v) := sparse_load_biUnion_le _ _ _ (fun e => (hz e).1)
        _ ≤ ∑ _∈cut a,(1:ℝ) := Finset.sum_le_sum (fun v _ => hBudget v)
        _ = _ := by simp [hCutA a ha]
      simpa [hL0] using hBound
  have hSum := Finset.sum_sdiff (f := z) (Finset.filter_subset (fun e => part j e=part j f) Q)
  change rankLoad z F+rankLoad z U=rankLoad z Q at hSum
  have hRaw : x f+rankLoad z Q≤(d:ℝ)+1-rankLoad z A-rankLoad z A/((d:ℝ)-1) := by
    linarith only [hRec,hCost,hSum]
  apply hRaw.trans_eq
  field_simp [show (d:ℝ)≠0 by linarith,show (d:ℝ)-1≠0 by linarith] <;> ring

#print axioms sparse_rainbow_actual_group_transfer
end
end MatroidBounds
