import Suite.MatroidV22SparseMixedProjection

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {F E C B V : Type} [Fintype B] [DecidableEq F] [DecidableEq E]
  [DecidableEq C] [DecidableEq B] [DecidableEq V]

/-- Rerouting one exceptional label through an alternate right neighbor
certifies independence in the original ranks, not merely in the lift. -/
theorem sparse_mixed_alternative_neighbor_reroute
    (π : F→E) (hπ : Function.Injective π)
    (part : C→E→B) (r : C×B→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (rc : C×B→Finset F→ℕ) (hrc : FiniteRankAxioms rc)
    (retained : C→B→Prop) (slot : C→F→V)
    (adj : C→B→E→V→Prop)
    (hRet : ∀ c b S,retained c b → rc (c,b) S=r (c,b) (S.image π))
    (hRes : ∀ c b S,¬retained c b → rc (c,b) S=(S.image (slot c)).card)
    (hAdj : ∀ c f,¬retained c (part c (π f)) → adj c (part c (π f)) (π f) (slot c f))
    (hMatch : ∀ c b,¬retained c b → ∀ S : Finset E,(∀ e∈S,part c e=b) →
      (∃ a : E→Option V,Set.InjOn a (↑S : Set E) ∧
        ∀ e∈S,∃ v,a e=some v ∧ adj c b e v) → r (c,b) S=S.card)
    (S : Finset F) (f : F) (hf : f∈S) (c₀ : C) (w : V)
    (hRes₀ : ¬retained c₀ (part c₀ (π f))) (hw : adj c₀ (part c₀ (π f)) (π f) w)
    (hGood : ∀ c,c≠c₀ → sparseDirectRank (fun c => part c ∘ π) rc c S=S.card)
    (hMinus : sparseDirectRank (fun c => part c ∘ π) rc c₀ (S.erase f)=(S.erase f).card)
    (hAvoid : ∀ a∈S,a≠f → part c₀ (π a)=part c₀ (π f) → slot c₀ a≠w) :
    commonRankIndependent (sparseDirectRank part r) (S.image π) := by
  classical
  intro c
  rw [sparse_direct_rank_independent_iff part r hr]
  intro b
  let T := S.filter (fun a => part c (π a)=b)
  let U := (S.image π).filter (fun a => part c a=b)
  have hTU : T.image π=U := by
    ext e
    simp only [T,U,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨a,⟨ha,hb⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,hb⟩
    · rintro ⟨⟨a,ha,rfl⟩,hb⟩
      exact ⟨a,⟨ha,hb⟩,rfl⟩
  have hCard : U.card=T.card := by rw [← hTU,Finset.card_image_of_injective _ hπ]
  change r (c,b) U=U.card
  have hLocal (h : c=c₀ → part c (π f)≠b) : rc (c,b) T=T.card := by
    by_cases hc : c=c₀
    · subst c
      have hEq : (S.erase f).filter (fun a => part c₀ (π a)=b)=T := by
        ext a
        simp only [T,Finset.mem_filter,Finset.mem_erase]
        exact ⟨fun ha => ⟨ha.1.2,ha.2⟩,fun ha => ⟨⟨fun he => h rfl (he ▸ ha.2),ha.1⟩,ha.2⟩⟩
      have hloc := (sparse_direct_rank_independent_iff _ _ hrc c₀ (S.erase f)).mp hMinus b
      change rc (c₀,b) ((S.erase f).filter (fun a => part c₀ (π a)=b))=((S.erase f).filter (fun a => part c₀ (π a)=b)).card at hloc
      rw [hEq] at hloc
      exact hloc
    · exact (sparse_direct_rank_independent_iff _ _ hrc _ _).mp (hGood c hc) b
  by_cases hb : retained c b
  · have hc : c=c₀ → part c (π f)≠b := by
      rintro rfl hh
      exact hRes₀ (hh.symm ▸ hb)
    rw [← hTU,← hRet c b T hb,hLocal hc]
    rw [hTU,hCard]
  · let aSlot (a : F) := if c=c₀ ∧ a=f then w else slot c a
    let inv (e : E) : Option V := if he : e∈U then some (aSlot ((Finset.mem_image.mp (hTU.symm ▸ he)).choose)) else none
    have hInv (a : F) (ha : a∈T) : inv (π a)=some (aSlot a) := by
      have hm : π a∈U := hTU ▸ Finset.mem_image_of_mem _ ha
      unfold inv
      rw [dif_pos hm]
      congr 2
      exact hπ ((Finset.mem_image.mp (hTU.symm ▸ hm)).choose_spec.2)
    have hInj : Set.InjOn aSlot (↑T : Set F) := by
      intro a ha b' hb' he
      by_cases hc : c=c₀
      · subst c
        by_cases haf : a=f
        · subst a
          apply Classical.byContradiction
          intro hne
          have hq := hAvoid b' (Finset.mem_filter.mp hb').1 (Ne.symm hne)
            ((Finset.mem_filter.mp hb').2.trans (Finset.mem_filter.mp ha).2.symm)
          simp [aSlot,(Ne.symm hne)] at he
          exact hq he.symm
        · by_cases hbf : b'=f
          · subst b'
            have hq := hAvoid a (Finset.mem_filter.mp ha).1 haf
              ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb').2.symm)
            simp [aSlot,haf] at he
            exact (hq he).elim
          · have hLoc := (sparse_direct_rank_independent_iff _ _ hrc c₀ (S.erase f)).mp hMinus b
            rw [hRes c₀ b _ hb] at hLoc
            apply Finset.card_image_iff.mp hLoc
              (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haf,(Finset.mem_filter.mp ha).1⟩,
                (Finset.mem_filter.mp ha).2⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbf,(Finset.mem_filter.mp hb').1⟩,
                (Finset.mem_filter.mp hb').2⟩)
            simpa [aSlot,haf,hbf] using he
      · have hLoc := hLocal (fun hn => (hc hn).elim)
        rw [hRes c b _ hb] at hLoc
        exact Finset.card_image_iff.mp hLoc ha hb' (by simpa [aSlot,hc] using he)
    apply hMatch c b hb U (fun e he => (Finset.mem_filter.mp he).2)
    refine ⟨inv,?_,?_⟩
    · intro e he a ha hEq
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (hTU.symm ▸ he)
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hTU.symm ▸ ha)
      rw [hInv u hu,hInv v hv] at hEq
      exact congrArg π (hInj hu hv (Option.some.inj hEq))
    · intro e he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (hTU.symm ▸ he)
      refine ⟨aSlot a,hInv a ha,?_⟩
      have hae := (Finset.mem_filter.mp ha).2
      by_cases h : c=c₀ ∧ a=f
      · obtain ⟨rfl,rfl⟩ := h
        simpa only [aSlot,and_self,if_true,hae] using hw
      · rw [show aSlot a=slot c a by simp [aSlot,h],← hae]
        exact hAdj c a (by simpa only [hae] using hb)

#print axioms sparse_mixed_alternative_neighbor_reroute
end
end MatroidBounds
