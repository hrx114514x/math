import Suite.PrattResumeCutoffBadOrGood
import Suite.PrattResumeHeightEndgameSets

namespace Pratt
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

theorem pratt_literal_cutoff_top_cover (Y M J : ℕ) (G : ℕ→Prop) (E Top : Finset ℕ)
    (hY : 3≤Y) (hG : ∀ q,G q→q.Prime ∧ q≤M)
    (hE : ∀ q, Y≤q→q≤M→q.Prime→¬G q→q∈E)
    (hTop : ∀ p∈Top,p.Prime ∧ Y≤p ∧ p≤M ∧ J≤cutoffHeight Y p) :
    Top⊆prattExceptionalTop M E G ∪ prattDeepGoodTop Y J M G := by
  classical
  intro p hp
  obtain ⟨hPrime,hPY,hPM,hJ⟩:=hTop p hp
  rcases pratt_cutoff_word_bad_or_good Y M J p G hY hPrime hPY hPM hJ with
    ⟨q,w,hqY,hqM,hq,hW,_,rfl,hLen⟩ | hbad | ⟨q,m,v,hqY,hqM,hq,hBad,hm,hmM,hr,hV,_,rfl⟩
  · apply Finset.mem_union_right
    unfold prattDeepGoodTop
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqY,hqM⟩,hq⟩,
      Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨pratt_finite_good_word_mem hG hW,hLen⟩,rfl⟩⟩
  · apply Finset.mem_union_left
    unfold prattExceptionalTop
    exact Finset.mem_union_left _ (hE p hPY hPM hPrime hbad)
  · apply Finset.mem_union_left
    unfold prattExceptionalTop
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨q,hE q hqY hqM hq hBad,?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨m,Finset.mem_Icc.mpr ⟨by omega,hmM⟩,?_⟩
    rw [if_pos hr]
    exact Finset.mem_image.mpr ⟨v,pratt_finite_good_word_mem hG hV,rfl⟩

#print axioms pratt_literal_cutoff_top_cover
end
end Pratt
