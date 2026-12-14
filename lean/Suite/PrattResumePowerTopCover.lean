import Suite.PrattResumeCutoffWordExplicit
import Suite.PrattResumeCarmichaelPowerMass
import Suite.PrattResumeCarmichaelActualEndpoint

namespace Pratt
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
theorem pratt_literal_power_top_cover (Y M : ℕ) (G : ℕ→Prop) (E : Finset ℕ)
    (hY : 3≤Y) (hG : ∀ q,G q→q.Prime ∧ q≤M)
    (hE : ∀ q, Y≤q→q≤M→q.Prime→¬G q→q∈E) :
    cutoffCarmichaelPowerTop Y M ⊆ prattExceptionalTop M E G ∪ prattPowerGoodTop Y M G := by
  classical
  intro p hp
  obtain ⟨hYr,hP⟩:=Finset.mem_filter.mp hp
  obtain ⟨hpY,hpM⟩:=Finset.mem_Icc.mp hYr
  obtain ⟨hp',q,hq,w,hw,hEnd⟩:=hP
  rcases pratt_given_cutoff_word_bad_or_good Y M p q G w hY hpM hw hEnd with
    ⟨hGood,hW,_⟩ | hbad | ⟨r,m,v,hrY,hrM,hr,hBad,hm,hmM,hrG,hV,_,rfl⟩
  · apply Finset.mem_union_right
    unfold prattPowerGoodTop
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hGood⟩,
      Finset.mem_image.mpr ⟨w,pratt_finite_good_word_mem hG hW,hEnd⟩⟩
  · apply Finset.mem_union_left
    unfold prattExceptionalTop
    exact Finset.mem_union_left _ (hE p hpY hpM hp' hbad)
  · apply Finset.mem_union_left
    unfold prattExceptionalTop
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨r,hE r hrY hrM hr hBad,?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨m,Finset.mem_Icc.mpr ⟨by omega,hmM⟩,?_⟩
    rw [if_pos hrG]
    exact Finset.mem_image.mpr ⟨v,pratt_finite_good_word_mem hG hV,rfl⟩

#print axioms pratt_literal_power_top_cover
end
end Pratt
