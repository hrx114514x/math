import Suite.FKSSamplingMarkAcceptance
import Suite.FKSGroupGainActualClip

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainNormalizedMarkLaw (p : Finset E→ℝ) (ω : ℝ) (m : Finset E) : ℝ :=
  p m/(1+ω)+if m=∅ then ω/(1+ω) else 0

theorem gain_normalized_mark_law (ed : E→Finset V) (p : Finset E→ℝ) (ω : ℝ)
    (hp : Law ed p) (hω : 0≤ω) : Law ed (gainNormalizedMarkLaw p ω) := by
  classical
  have hD : 0<1+ω := by linarith only [hω]
  refine ⟨?_,?_,?_⟩
  · intro m
    unfold gainNormalizedMarkLaw
    exact add_nonneg (div_nonneg (hp.1 m) hD.le) (by split <;> positivity)
  · unfold gainNormalizedMarkLaw
    simp only [Finset.sum_add_distrib,← Finset.sum_div,hp.2.1,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    field_simp
  · intro m hm
    by_cases HE : m=∅
    · subst m
      simp [Matching]
    · apply hp.2.2 m
      simpa [gainNormalizedMarkLaw,HE,div_pos_iff_of_pos_right hD] using hm

theorem gain_normalized_mark_marginal (p : Finset E→ℝ) (ω : ℝ) (e : E) :
    marginal (gainNormalizedMarkLaw p ω) e=marginal p e/(1+ω) := by
  unfold marginal
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m=∅
  · subst m
    simp
  · by_cases he : e∈m <;> simp [gainNormalizedMarkLaw,hm,he]

theorem gain_marks_empty_already_exceptional (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (p : Finset E→ℝ) (Bad : Finset E→Prop)
    (hτ : 0<τ) (hσ : σ<1) (hH : (priceHigh h τ Finset.univ).Nonempty)
    (hTest : SamplingTests ed h p Bad τ (σ*τ)) (he : 0<p ∅) : Bad ∅ := by
  by_contra HB
  obtain ⟨e,he'⟩ := hH
  have hh := (Finset.mem_filter.mp he').2
  have HT := hTest.insert ∅ he HB {e} (by simp) (singleton_sampling_matching ed e)
    (fun j hj=>by rwa [Finset.mem_singleton.mp hj])
  have H : insertionMove ed ∅ {e}={e} := by simp [insertionMove]
  rw [H] at HT
  norm_num [samplingPrice] at HT
  have hL := mul_lt_mul_of_pos_right hσ hτ
  linarith only [HT,hL,hh]

theorem gain_normalized_mark_tests (ed : E→Finset V) (h : E→ℝ) (τ σ ω : ℝ)
    (p : Finset E→ℝ) (Bad : Finset E→Prop)
    (hω : 0≤ω) (hTest : SamplingTests ed h p Bad τ (σ*τ)) :
    SamplingTests ed h (gainNormalizedMarkLaw p ω) (fun m=>Bad m∨m=∅) τ (σ*τ) := by
  have hD : 0<1+ω := by linarith only [hω]
  have hp (m : Finset E) (hm : 0<gainNormalizedMarkLaw p ω m) (hb : ¬(Bad m∨m=∅)) : 0<p m ∧ ¬Bad m := by
    have hn : m≠∅ := fun H=>hb (Or.inr H)
    refine ⟨?_,fun H=>hb (Or.inl H)⟩
    simpa [gainNormalizedMarkLaw,hn,div_pos_iff_of_pos_right hD] using hm
  exact ⟨fun s hs hb=>hTest.insert s (hp s hs hb).1 (hp s hs hb).2,
    fun s t hs ht hb hc=>hTest.flip s t (hp s hs hb).1 (hp t ht hc).1 (hp s hs hb).2 (hp t ht hc).2,
    fun s t hs ht hb hc=>hTest.flipInsert s t (hp s hs hb).1 (hp t ht hc).1 (hp s hs hb).2 (hp t ht hc).2⟩

theorem gain_normalized_event_upper (p : Finset E→ℝ) (ω : ℝ)
    (hp : ∀ m,0≤p m) (hω : 0≤ω) (A B : Finset E→Prop)
    (H : ∀ m,0<p m→B m→A m) :
    sampleBadMass (gainNormalizedMarkLaw p ω) B≤sampleBadMass p A+ω := by
  classical
  have hD : 0<1+ω := by linarith only [hω]
  have hD' : 1≤1+ω := by linarith only [hω]
  have HN (z : ℝ) (hz : 0≤z) : z/(1+ω)≤z :=
    (div_le_iff₀ hD).mpr (le_mul_of_one_le_right hz hD')
  unfold sampleBadMass
  have HE : (∑ m : Finset E,if m=∅ then ω else 0)=ω := by simp
  conv_rhs => rw [← HE,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m _
  have HD (hm : B m) : p m/(1+ω) ≤ (if A m then p m else 0) := by
    by_cases hs : 0<p m
    · simpa [H m hs hm] using HN (p m) (hp m)
    · simp [le_antisymm (le_of_not_gt hs) (hp m)]
  by_cases hm : B m
  · rw [if_pos hm]
    unfold gainNormalizedMarkLaw
    exact add_le_add (HD hm) (by split <;> simp [HN ω hω])
  · rw [if_neg hm]
    exact add_nonneg (by split <;> simp [hp]) (by split <;> simp [hω])

#print axioms gain_normalized_mark_law
#print axioms gain_normalized_mark_tests
#print axioms gain_normalized_event_upper
end
end FKS
