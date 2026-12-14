import Suite.FKSSamplingMoveEnumeration
import Suite.FKSSamplingProgressReduction

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem card_bounded_biUnion {ι A : Type*} [DecidableEq A] (S : Finset ι) (F : ι→Finset A)
    (d : ℕ) (H : ∀ i∈S,(F i).card≤d) : (S.biUnion F).card≤S.card*d := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ i∈S,d := Finset.sum_le_sum H
    _ = _ := by simp

theorem sampling_insertion_choices_card (ed : E→Finset V) :
    (samplingInsertionChoices ed).card≤4*(Fintype.card E+1)^3 := by
  classical
  unfold samplingInsertionChoices
  apply (Finset.card_filter_le _ _).trans
  have H := card_bounded_biUnion (Finset.range 4)
    (fun k=>(Finset.univ : Finset E).powersetCard k) ((Fintype.card E+1)^3) (by
      intro k hk
      rw [Finset.card_powersetCard,Finset.card_univ]
      have hK := Finset.mem_range.mp hk
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) k).trans
        (Nat.pow_le_pow_right (by omega) (by omega))))
  simpa only [Finset.card_range] using H

theorem sampling_flip_plus_card (ed : E→Finset V) (m : Finset E) :
    (samplingFlipPlusOne ed m).card≤Fintype.card E+1 := by
  unfold samplingFlipPlusOne
  exact (Finset.card_insert_le _ _).trans
    (by simpa only [Finset.card_univ] using Nat.add_le_add_right Finset.card_image_le 1)

theorem sampling_component_count (ed : E→Finset V) (s t : Finset E) :
    (listedMatchingComponents ed s t).card≤s.card+t.card := by
  classical
  unfold listedMatchingComponents
  simpa only [Finset.card_univ,Fintype.card_sum,Fintype.card_coe] using
    (Finset.card_image_le (f:=linkComponentMk ed s t) (s:=Finset.univ))

theorem sampling_flips_at_threshold_card (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s t : Finset E)
    (n : ℕ) (hs : s.card≤n) (ht : t.card≤n) :
    (flipsAtSamplingThreshold ed h τ s t).card≤2*n*(Fintype.card E+1) := by
  classical
  unfold flipsAtSamplingThreshold
  apply (card_bounded_biUnion _ _ _ (fun C _=>sampling_flip_plus_card ed _)).trans
  apply Nat.mul_le_mul_right
  have H := sampling_component_count ed (priceHigh h τ s) (priceHigh h τ t)
  have hS : (priceHigh h τ s).card≤s.card := Finset.card_filter_le _ _
  have hT : (priceHigh h τ t).card≤t.card := Finset.card_filter_le _ _
  omega

/-- The exact enumerator has polynomially many distinct outputs as a
function of actual support, edge count and sample matching size. This
is a candidate bound, not a bit-time bound on an implementation. -/
theorem sampling_move_enumeration_polynomial (ed : E→Finset V) (h : E→ℝ)
    (P : Finset E→ℝ) (n : ℕ) (hc : ∀ s,0<P s→s.card≤n) :
    let k := (samplingSupportList P).card
    let d := Fintype.card E+1
    (samplingMoveEnumeration ed h P).card≤k+4*k*d^3+2*n*k^2*d^2 := by
  classical
  let S := samplingSupportList P
  let k := S.card
  let d := Fintype.card E+1
  let I (s : Finset E) := (samplingInsertionChoices ed).image (insertionMove ed s)
  let F (s t : Finset E) := (samplingThresholds h).biUnion (fun τ=>flipsAtSamplingThreshold ed h τ s t)
  have hSI (s : Finset E) (hs : s∈S) : s.card≤n := hc s (Finset.mem_filter.mp hs).2
  have HI : (S.biUnion I).card≤k*(4*d^3) := card_bounded_biUnion _ _ _ (fun s _=>
    Finset.card_image_le.trans (sampling_insertion_choices_card ed))
  have HF (s t : Finset E) (hs : s∈S) (ht : t∈S) :
      (F s t).card≤d*(2*n*d) :=
    (card_bounded_biUnion _ _ _ (fun τ _=>sampling_flips_at_threshold_card ed h τ s t n
      (hSI s hs) (hSI t ht))).trans (Nat.mul_le_mul_right _ (sampling_thresholds_card h))
  have HT : (S.biUnion (fun s=>S.biUnion (F s))).card≤k*(k*(d*(2*n*d))) :=
    card_bounded_biUnion _ _ _ (fun s hs=>card_bounded_biUnion _ _ _ (fun t ht=>HF s t hs ht))
  change ((S ∪ S.biUnion I) ∪ S.biUnion (fun s=>S.biUnion (F s))).card≤k+4*k*d^3+2*n*k^2*d^2
  calc
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (k+k*(4*d^3))+k*(k*(d*(2*n*d))) :=
      Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left HI _)) HT
    _ = _ := by ring

theorem actual_sampling_insert_matching (ed : E→Finset V) (s u : Finset E)
    (hs : Matching ed s) (hu : Matching ed u) : Matching ed (insertionMove ed s u) := by
  classical
  intro e he f hf hn
  rcases Finset.mem_union.mp he with HE|HE <;> rcases Finset.mem_union.mp hf with HF|HF
  · exact hs _ (Finset.mem_sdiff.mp HE).1 _ (Finset.mem_sdiff.mp HF).1 hn
  · by_contra hdis
    exact (Finset.mem_sdiff.mp HE).2 (Finset.mem_biUnion.mpr
      ⟨f,HF,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp HE).1,fun D=>hdis D.symm⟩⟩)
  · by_contra hdis
    exact (Finset.mem_sdiff.mp HF).2 (Finset.mem_biUnion.mpr
      ⟨e,HE,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp HF).1,hdis⟩⟩)
  · exact hu e HE f HF hn

theorem actual_component_sampling_flip_matching (ed : E→Finset V) (h : E→ℝ)
    (τ : ℝ) (s t : Finset E) (hs : Matching ed s) (ht : Matching ed t)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t)) :
    Matching ed (samplingComponentFlip ed h τ s t C) := by
  obtain ⟨_,hR,_,hCl⟩ := matchingComponent_closures ed (priceHigh h τ s) (priceHigh h τ t) C
  have hF := hR.trans (Finset.filter_subset _ _)
  exact samplingFlip_is_matching ed h τ _ _ _ hs (fun e he f hf H=>ht e (hF he) f (hF hf) H) hCl

theorem actual_sampling_move_matching (ed : E→Finset V) (h : E→ℝ) (P : Finset E→ℝ)
    (hP : Law ed P) (m : Finset E) (hm : InSamplingMoveList ed h P m) : Matching ed m := by
  rcases hm with hm|⟨s,hs,u,_,hU,rfl⟩|⟨s,t,hs,ht,τ,_,C,_,hF|⟨e,hE⟩⟩
  · exact hP.2.2 _ hm
  · exact actual_sampling_insert_matching ed _ _ (hP.2.2 _ hs) hU
  · rw [hF]
    exact actual_component_sampling_flip_matching ed h τ s t (hP.2.2 _ hs) (hP.2.2 _ ht) C
  · rw [hE]
    exact actual_sampling_insert_matching ed _ _ (actual_component_sampling_flip_matching ed h τ s t
      (hP.2.2 _ hs) (hP.2.2 _ ht) C) (singleton_sampling_matching ed e)

theorem sampling_mean_eq_marginal_value (h : E→ℝ) (P : Finset E→ℝ) :
    (∑ s,P s*samplingPrice h s)=∑ e,h e*marginal P e := by
  classical
  unfold samplingPrice marginal
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ s : Finset E,∑ e : E,if e∈s then P s*h e else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ e : E,∑ s : Finset E,if e∈s then P s*h e else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro s _
      by_cases H : e∈s <;> simp [H,mul_comm]

/-- A concrete matching in the polynomial list, provided only the named
one-price stable comparison from the geometric section. -/
theorem actual_sampling_enumerated_progress (ed : E→Finset V) (h x : E→ℝ)
    (P : Finset E→ℝ) (n : ℕ) (hn : 2≤n)
    (hP : Law ed P) (hc : ∀ m,0<P m→m.card≤n)
    (hh : ∀ e,0≤h e) (hh1 : ∀ e,h e≤1) (hne : ∀ e,(ed e).Nonempty)
    (g : E) (hg : h g=1) (hMarg : ∀ e,marginal P e≤edgeMass ed x e)
    (hRed : HasReducedSamplingGap ed x n) (hStable : ActualSamplingStableComparison ed h P n) :
    ∃ m∈samplingMoveEnumeration ed h P, Matching ed m ∧
      (∑ e,h e*marginal P e)+samplingLambda n<samplingPrice h m := by
  obtain ⟨m,hm,HG⟩ := actual_sampling_progress_from_stability ed h x P n hn
    hP.2.1 hP.1 hc hh hh1 hne g hg hMarg hRed hStable
  rw [sampling_mean_eq_marginal_value] at HG
  exact ⟨m,(mem_samplingMoveEnumeration ed h P hh m).mpr hm,actual_sampling_move_matching ed h P hP m hm,HG⟩

#print axioms sampling_move_enumeration_polynomial
#print axioms actual_sampling_enumerated_progress
end
end FKS
