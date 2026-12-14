import Suite.MatroidV10OneThirdSlotLedger
import Suite.MatroidV10OneThirdParallelSlot
import Suite.MatroidV10OneThirdRuleExtraction
import Suite.MatroidV10OneThirdPivotIdentity

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Fintype E] [Fintype C]

def oneThirdSlot (n : C → ℕ) (part : ∀ c, E → Fin (n c+1)) (f : E) (c : C) : Finset E :=
  Finset.univ.filter (fun e => part c e = part c f)

section
variable (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (P : Finset E) (n : C → ℕ) (part : ∀ c, E → Fin (n c+1))
    (localRank : ∀ c, Fin (n c+1) → Finset E → ℕ)
    (hd : ∀ c A, r c A = ∑ b : Fin (n c+1), localRank c b (A.filter (fun e => part c e=b)))
    (h0 : ∀ c b, localRank c b ∅ = 0)
    (hcard : ∀ c b F, localRank c b F ≤ F.card)
    (hmono : ∀ c b ⦃U W⦄, U ⊆ W → localRank c b U ≤ localRank c b W)
    (hsimple : ∀ c f, f ∈ P → ∀ F : Finset E,
      (∀ a ∈ F, part c a = part c f) → localRank c (part c f) F ≤ 1)

include hr localRank hd h0 hcard hmono hsimple

theorem one_third_parallel_incidence_count (S : Finset E) (hS : commonRankIndependent r S) (e : E) :
    (((S ∩ P).product (Finset.univ : Finset C)).filter
      (fun a => e ∈ oneThirdSlot n part a.1 a.2)).card =
      (goodBlockingColors r P S e).card := by
  classical
  let V := ((S ∩ P).product (Finset.univ : Finset C)).filter
    (fun a => e ∈ oneThirdSlot n part a.1 a.2)
  have hPar (f : E) (hf : f∈P) (c : C) : e ∈ oneThirdSlot n part f c ↔ realParallel (r c) f e := by
    unfold oneThirdSlot
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact simple_fiber_iff_real_parallel (part c) (localRank c) (r c) (hd c) (h0 c)
      (hr.singleton c) f e (hsimple c f hf)
  have hImg : V.image Prod.snd = goodBlockingColors r P S e := by
    ext c
    constructor
    · intro h
      obtain ⟨⟨f,a⟩,hf,hac⟩ := Finset.mem_image.mp h
      change a=c at hac
      subst a
      have ⟨h1,h2⟩ := Finset.mem_filter.mp hf
      have hfP := (Finset.mem_product.mp h1).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,hfP,(hPar f (Finset.mem_inter.mp hfP).2 c).1 h2⟩
    · intro h
      obtain ⟨f,hf,hPar'⟩ := (Finset.mem_filter.mp h).2
      exact Finset.mem_image.mpr ⟨⟨f,c⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hf,Finset.mem_univ _⟩,(hPar f (Finset.mem_inter.mp hf).2 c).2 hPar'⟩,rfl⟩
  have hInj : Set.InjOn Prod.snd (↑V : Set (E × C)) := by
    rintro ⟨f,c⟩ hf ⟨g,d⟩ hg h
    change c=d at h
    subst d
    have ⟨hfsp,hfIn⟩ := Finset.mem_filter.mp hf
    have ⟨hgsp,hgIn⟩ := Finset.mem_filter.mp hg
    have fMem := (Finset.mem_inter.mp (Finset.mem_product.mp hfsp).1)
    have gMem := (Finset.mem_inter.mp (Finset.mem_product.mp hgsp).1)
    have hff := (hPar f fMem.2 c).1 hfIn
    have hgg := (hPar g gMem.2 c).1 hgIn
    have hp (p : E) (hp : realParallel (r c) p e) : r c {e,p} ≤ 1 := by
      rw [Finset.pair_comm]
      exact hp.2.2
    have hfgeq := unique_selected_parallel_in_color (r c) (hr.mono c) (hr.submod c)
      (hr.cardLe c) (hr.step c) S (hS c) e f g fMem.1 gMem.1 hff.2.1 hff.1 (hp f hff) (hp g hgg)
    subst g
    rfl
  change V.card = _
  rw [← hImg,Finset.card_image_of_injOn hInj]

theorem one_third_simple_slot_intersection_count
    (S : Finset E) (hS : commonRankIndependent r S) (f : E) (hf : f ∈ P) :
    (∑ c : C, ((oneThirdSlot n part f c ∩ S).card : ℝ)) = (blockerColors r S f).card := by
  classical
  have hh (c : C) := simple_slot_hits_iff_blocked (part c) (localRank c) (r c)
    (hd c) (h0 c) (hmono c) (hcard c) f S (hS c) (hr.singleton c f) (hsimple c f hf)
  simp_rw [oneThirdSlot,hh]
  unfold blockerColors
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> norm_num

theorem one_third_selected_is_singleton_in_own_slot
    (S : Finset E) (hS : commonRankIndependent r S) (f : E) (hf : f ∈ S ∩ P) (c : C) :
    oneThirdSlot n part f c ∩ S = {f} := by
  classical
  have hh := simple_slot_hits_iff_blocked (part c) (localRank c) (r c)
    (hd c) (h0 c) (hmono c) (hcard c) f S (hS c) (hr.singleton c f) (hsimple c f (Finset.mem_inter.mp hf).2)
  rw [Finset.insert_eq_of_mem (Finset.mem_inter.mp hf).1,if_pos rfl] at hh
  symm
  apply Finset.eq_of_subset_of_card_le
  · apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_inter.mpr ⟨by simp [oneThirdSlot],(Finset.mem_inter.mp hf).1⟩
  · simpa [oneThirdSlot] using hh.le

end

#print axioms one_third_parallel_incidence_count
#print axioms one_third_simple_slot_intersection_count
#print axioms one_third_selected_is_singleton_in_own_slot
end
end MatroidBounds
